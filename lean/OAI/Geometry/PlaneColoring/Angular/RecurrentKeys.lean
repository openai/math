module

public import OAI.Geometry.PlaneColoring.Pipes.Basic

/-!
# Recurrent keys

A key on each side of each angle determines arcs of a directed graph. We
want reachability from just after any arc to just before any other arc. We
give a local criterion for this recurrence, using simultaneous interpolation
of a finite set of readings. The criterion (`RegularKey`) composes nicely:
it suffices to check it per component of a finite product key.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Angular
open Filter _root_.Topology Set Relation Pipes

variable {K K' : Type}

def KeyArc (f : Ang → Bool → K) (x y : K) : Prop :=
  ∃ a, f a false = x ∧ f a true = y

/-- Can get from after any arc to before any arc (including itself). -/
def Recurrent (f : Ang → Bool → K) : Prop :=
  ∀ a b, ReflTransGen (KeyArc f) (f a true) (f b false)

variable {H : Cover}

def MatchSamples (s : Score H) (S : Finset ℂ) (a b : ℝ) : Prop :=
  ∀ x ∈ S, ∀ k : ℤ, s.letter x ((a : Ang)+k) true = s.letter x ((b : Ang)+k) false

/-- Near each t, for short jumps on one side of t (endpoint t allowed),
agreement of samples across the jump for some finite list of centers
implies matching keys. `rev` is true if keys are in reversed orientation. -/
def RegularKey (s : Score H) (rev : Bool) (f : Ang → Bool → K) : Prop :=
  ∀ t : ℝ, ∀ᶠ S in atTop, ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t),
    z.1 < z.2 → (z.2 ≤ t ∨ t ≤ z.1) → MatchSamples s S z.1 z.2 →
      f z.1 (!rev) = f z.2 rev

namespace RegularKey
variable {s : Score H} {rev : Bool} {f : Ang → Bool → K}

theorem const (x : K) : RegularKey s rev (fun _ _ => x) :=
  fun _ => .of_forall fun _ => .of_forall fun _ _ _ _ => rfl

theorem map (hf : RegularKey s rev f) (g : K → K') :
    RegularKey s rev (fun a b => g (f a b)) :=
  fun t => (hf t).mono fun _ h => h.mono fun _ hr h1 h2 h3 => congrArg _ (hr h1 h2 h3)

theorem pair (hf : RegularKey s rev f) {f' : Ang → Bool → K'} (hg : RegularKey s rev f') :
    RegularKey s rev (fun a b => (f a b, f' a b)) :=
  fun t => (hf t).mp ((hg t).mono fun _ hy hx =>
    (hx.and hy).mono fun _ h h1 h2 h3 => Prod.ext (h.1 h1 h2 h3) (h.2 h1 h2 h3))

theorem pi {ι : Type} [Finite ι] {F : ι → Ang → Bool → K} (hf : ∀ i, RegularKey s rev (F i)) :
    RegularKey s rev (fun a b i => F i a b) :=
  fun t => (eventually_all.mpr fun i => hf i t).mono fun _ h =>
    (eventually_all.mpr h).mono fun _ hz h1 h2 h3 => funext fun i => hz i h1 h2 h3

private theorem induction_lt {R : ℝ → ℝ → Prop}
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (loc : ∀ t, ∃ l < t, ∃ r > t, (∀ x ∈ Ioo l t, R x t) ∧ (∀ x ∈ Ioo t r, R t x))
    {a b} (hab : a < b) : R a b := by
  let S := {x | R a x ∧ x ≤ b}
  have bd : BddAbove S := ⟨b, fun _ h => h.2⟩
  have ne : S.Nonempty := by
    obtain ⟨_, _, _, h, _, hr⟩ := loc a
    obtain ⟨x, h1, h2⟩ := exists_between (lt_min h hab)
    exact ⟨x, hr x ⟨h1, (lt_min_iff.mp h2).1⟩, (lt_min_iff.mp h2).2.le⟩
  obtain ⟨l, h1, r, h2, hl, hr⟩ := loc (sSup S)
  have rc : R a (sSup S) := by
    obtain ⟨x, hx, hx'⟩ := exists_lt_of_lt_csSup ne h1
    rcases (le_csSup bd hx).lt_or_eq with h | rfl
    · exact trans hx.1 (hl x ⟨hx', h⟩)
    · exact hx.1
  rcases (csSup_le ne fun _ h => h.2).lt_or_eq with h | h
  · obtain ⟨x, hx, hx'⟩ := exists_between (lt_min h2 h)
    have : x ∈ S :=
      ⟨trans rc (hr x ⟨hx, (lt_min_iff.mp hx').1⟩), (lt_min_iff.mp hx').2.le⟩
    exact (hx.not_ge (le_csSup bd this)).elim
  · exact h ▸ rc

private theorem lift_chain {P Q : ℝ → ℝ → Prop} {l r : ℝ}
    (hop : ∀ x y, l ≤ x → y ≤ r → x < y → P x y → Q x y)
    (path : TransGen (fun x y => x < y ∧ P x y) l r) :
    TransGen Q l r := by
  suffices ∀ z, TransGen (fun x y => x < y ∧ P x y) l z → z ≤ r → l < z ∧ TransGen Q l z
    from (this r path le_rfl).2
  intro z h
  induction h with
  | single h => exact fun hz => ⟨h.1, .single (hop _ _ le_rfl hz h.1 h.2)⟩
  | tail _ h ih =>
    intro hz
    obtain ⟨hlt, path⟩ := ih (h.1.le.trans hz)
    exact ⟨hlt.trans h.1, path.tail (hop _ _ hlt.le hz h.1 h.2)⟩

/-- Interpolation by strictly increasing chain on the real lift, with each
step matching right key to left key (or left to right if `rev`). -/
theorem interp (hf : RegularKey s rev f) {x y : ℝ} (h : x < y) :
    TransGen (fun a b : ℝ => a < b ∧ f a (!rev) = f b rev) x y := by
  refine induction_lt TransGen.trans ?_ h
  intro t
  classical
  obtain ⟨S, hS⟩ := (hf t).exists
  obtain ⟨U, hu, V, hv, hprod⟩ := mem_nhds_prod_iff.mp hS
  obtain ⟨l, r, ht, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu hv)
  have subpath {a b : ℝ} (ab : a < b) (ha : l < a) (hb : b < r) (side : b ≤ t ∨ t ≤ a) :
      TransGen (fun u v : ℝ => u < v ∧ f u (!rev) = f v rev) a b := by
    refine lift_chain ?_ (s.interp S ab)
    intro u v au vb uv eq
    have h1 := ha.trans_le au
    have h2 := vb.trans_lt hb
    have p : (u,v) ∈ U ×ˢ V := ⟨(hsub ⟨h1, uv.trans h2⟩).1, (hsub ⟨h1.trans uv, h2⟩).2⟩
    exact ⟨uv, hprod p uv (side.imp vb.trans (·.trans au)) eq⟩
  exact ⟨l, ht.1, r, ht.2, fun _ h => subpath h.2 h.1 ht.2 (.inl le_rfl),
    fun _ h => subpath h.1 ht.1 h.2 (.inr le_rfl)⟩

theorem recurrent (hf : RegularKey s rev f) : Recurrent f := by
  let : Fact ((0 : ℝ) < 6) := ⟨by norm_num⟩
  have lift (a b : Ang) : ∃ x y : ℝ, (x : Ang) = a ∧ (y : Ang) = b ∧ x < y :=
    let x : ℝ := AddCircle.equivIoc _ 0 a
    let y := AddCircle.equivIoc _ x b
    ⟨x, y, AddCircle.coe_equivIoc, AddCircle.coe_equivIoc, y.2.1⟩
  intro a b
  cases rev with
  | false =>
    obtain ⟨x, y, rfl, rfl, h⟩ := lift a b
    have p : TransGen (fun u v : ℝ => u < v ∧ f u true = f v false) x y := hf.interp h
    clear h
    induction p with
    | single e => simp only [e.2]; exact .refl
    | tail _ e ih => exact ih.tail ⟨_, rfl, e.2⟩
  | true =>
    obtain ⟨x, y, rfl, rfl, h⟩ := lift b a
    have p : TransGen (fun u v : ℝ => u < v ∧ f u false = f v true) x y := hf.interp h
    clear h
    induction p with
    | single e => simp only [e.2]; exact .refl
    | tail _ e ih => exact ih.head ⟨_, e.2, rfl⟩

end RegularKey
end OAI.Geometry.PlaneColoring.Angular
