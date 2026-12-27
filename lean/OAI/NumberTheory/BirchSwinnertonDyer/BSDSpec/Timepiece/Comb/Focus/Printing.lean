module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus.Spread
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Rails
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Weft.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Uniform

/-!
# Representation: printing a new net
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
open scoped Classical

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

open BSD.P3.Radial Function Function.Embedding

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C} [Length.Complete C]
variable {D : Type*} [Category* D] [Abelian D] [Length D] {Y : D}
variable {G : Grid (End X)} {E : Type} [Fintype E]

/-- What it means to have built the net from palette data. -/
structure Print (W : Weft G) (L : Layout G E) (ρ : L.palette →+* End Y)
    (k : G.Kind) (N : Net (E ⊕ Bool) Y) : Prop where
  c_eq : N.c = (L.frame k 0).geo.c
  traces : Traces (L.spread ρ) (.refl _) (fun n => W.net (L.frame k n)) N

namespace Layout

variable (L : Layout G E) (W : Weft G) (ρ : L.palette →+* End Y)
    (k : G.Kind)

/-- Transfer the dyadic witnesses and the entire glass at once;
that is enough to get volumes right. -/
lemma geometry [Length.Complete D] :
    ∃ Z : Geometry (E ⊕ Bool) Y, Z.c = (L.frame k 0).geo.c ∧
      ∀ s, (L.spread ρ).Says (fun n => (L.frame k n).geo.cut s) (Z.cut s) := by
  let F := L.frame k
  let c := (F 0).geo.c
  choose p hp using fun m s => L.stamp_exists ρ _ (L.mem_palette_of k _
    (fun n z hz => (F n).commutes_proj_of_reg z hz m s))
  let S := L.stamp ρ
  let P m : Glass (E ⊕ Bool) (End Y) :=
    { cut := p m
      top := (hp m _).eq S.one (fun _ => Geometry.proj_top ..)
      compl s := (hp m _).eq (S.one.sub (hp m s)) (fun _ => Geometry.proj_compl ..)
      inf s t := (hp m _).eq ((hp m s).mul (hp m t)) (fun _ => Geometry.proj_inf ..) }
  have cl (m) : (P m) (cell c m) = 1 := (hp m _).eq S.one (fun n => by
    change (F n).geo.proj m (cell (F n).geo.c m) = 1
    simp)
  obtain ⟨r, R, scale, mem, bin, comm, hr⟩ := L.tracks ρ k
  have vols (m) := (P m).mass_of_rail c m r scale
    (fun i a => (hp m _).eq (hr ..) (fun n => (F n).proj_ax m i a))
    (fun i => ⟨R i, bin i, fun j ne x hx _ => comm i j ne x hx _ (mem ..)⟩)
  refine ⟨.ofGlass c (F 0).geo.pos P cl vols, rfl, fun s => ?_⟩
  exact (diagonal_spread (fun m => hp m s)).congr (fun n => ((F n).geo.cut_eq s).symm)

lemma palette_eval (t : Term (E ⊕ Bool)) (i j) :
    (fun n => ((W.net (L.frame k n)).eval t).entry i j) ∈ L.palette := by
  exact L.mem_palette_of k _ (fun n z hz => W.eval_entry _ (z := z) hz t i j)

/-- Entry in the palette. -/
def ink (t : Term (E ⊕ Bool)) (i j : Cell (E ⊕ Bool)) : L.palette :=
  ⟨_, L.palette_eval W k t i j⟩

lemma read_ink (n : ℕ) (t : Term (E ⊕ Bool)) (i j) :
    L.read n (L.ink W k t i j) = ((W.net (L.frame k n)).eval t).entry i j := rfl

/-- With any representation, we can build a net. -/
lemma exists_print [Length.Complete D] : ∃ N, Print W L ρ k N := by
  obtain ⟨Z, hZ, cut⟩ := L.geometry ρ k
  have hw (a r t) :
      ∃ w, (L.spread ρ).Says (fun n => (W.net (L.frame k n)).wr a r t) w := by
    apply L.spread_exists
    · exact Net.uniform_wr (c := (L.frame k 0).geo.c)
        (fun n => W.net (L.frame k n)) (fun _ => rfl) a r t
    · intro i j
      simpa using L.palette_eval W k (.wr a r t) i j
  choose w wr using hw
  have h : Pattern (L.spread ρ) (.refl _) (fun n => W.net (L.frame k n)) Z w :=
    ⟨cut, wr⟩
  exact ⟨h.net, hZ, h.traces⟩

lemma ink_base (t : Term E) (i j) : L.ink W k (Term.onAxes inl t) i j ∈ L.base := by
  change L.shift _ = _
  apply L.read_inj
  intro n
  rw [read_shift, read_ink, RingHom.id_apply, read_ink, W.eval_onAxes,
    W.eval_onAxes, along_inl, along_inl]

end Layout

namespace Print

variable {L : Layout G E} {W : Weft G} {ρ : L.palette →+* End Y} {k : G.Kind}
    {N : Net (E ⊕ Bool) Y} (h : Print W L ρ k N)
include h

lemma eval (t : Term (E ⊕ Bool)) :
    (L.spread ρ).Says (fun n => (W.net (L.frame k n)).eval t) (N.eval t) := by
  simpa using h.traces.eval t

lemma wr (a r t) :
    (L.spread ρ).Says (fun n => (W.net (L.frame k n)).wr a r t) (N.wr a r t) :=
  h.traces.wr a r t

lemma cut (s) :
    (L.spread ρ).Says (fun n => (W.net (L.frame k n)).cut s) (N.cut s) :=
  h.traces.cut s

lemma ink (t : Term (E ⊕ Bool)) (i j) :
    ρ (L.ink W k t i j) = (N.eval t).entry i j :=
  (L.stamp ρ).unique ⟨_, fun _ => rfl, rfl⟩ (Layout.entry_stamp (h.eval t) i j)

lemma transitive {r} (ht : W.Transitive r) : N.Transitive r :=
  h.traces.transitive r (fun _ => ht.net _)

lemma extend {I : Type} [Fintype I] (e : I ↪ E ⊕ Bool) (t : Term I) :
    ∃ M, (L.spread ρ).Says
      (fun n => (W.net ((L.frame k n).along e)).eval t) M ∧
      N.eval (Term.onAxes e t) = onAxes e M :=
  Layout.of_along e ((h.eval _).congr (fun _ => W.eval_onAxes _ e t))

/-- Early tests now over the image of the base. -/
lemma left (t : Term E) :
    ∃ M : LM E (End Y), (∀ i j, M.entry i j ∈ L.base.map ρ) ∧
      N.eval (Term.onAxes inl t) = onAxes inl M := by
  obtain ⟨M, stamp, eq⟩ := h.extend inl t
  refine ⟨M, fun i j => ?_, eq⟩
  simp only [Layout.along_inl] at stamp
  obtain ⟨z, hz, -, e⟩ := Layout.of_const (Layout.entry_stamp stamp i j)
  exact ⟨z, hz, e⟩

/-- Late tests now over the image of the rear. -/
lemma right (t : Term Bool) :
    ∃ M : LM Bool (End Y), (∀ i j, M.entry i j ∈ L.rear.map ρ) ∧
      N.eval (Term.onAxes inr t) = onAxes inr M := by
  obtain ⟨M, stamp, eq⟩ := h.extend inr t
  simp only [Layout.along_inr] at stamp
  refine ⟨M, fun i j => Layout.of_late (Layout.entry_stamp stamp i j) ?_, eq⟩
  exact fun n z hz => W.eval_entry (L.late k n) (z := z) (fun y hy => (hz y hy).symm) t i j

end Print

/-! ## Rescaling agreement on a pair

For carrying the tuning data into a series of variants, all we
need are pairwise facts: agreement on the Laurent matrices for
strips, total thresholds and rewrites.
-/

variable {W : Weft G}
/-- Hypotheses to rescale a pair. -/
structure Matched (W : Weft G) (P P' : G.Pair) (d : ℝ) : Prop where
  pos : 0 < d
  high_eq (i m a) : (P.track i).high m a = (P'.track i).high m (d * a)
  restricts (r : ℝ) : (W.slot P r).Restricts (W.slot P' (d * r))

namespace Matched

variable {P P' : G.Pair} {d : ℝ}

omit [Length C] [Length.Complete C] in
theorem tuned {p : Nat.Primes} (T : Tuning p W) (j : ℤ) (e : Bool ↪ G.Axis) :
    Matched W (uniform e (T.chart 0)) (uniform e (T.chart j)) ((p : ℝ) ^ j) where
  pos := zpow_pos (by exact_mod_cast p.prop.pos) _
  high_eq i m a := (T.cells _ _ _ _).symm
  restricts r := (T.seam j e r).1

omit [Length C] [Length.Complete C] in
theorem refl (W : Weft G) (P : G.Pair) : Matched W P P 1 where
  pos := one_pos
  high_eq _ _ _ := by rw [one_mul]
  restricts r := by
    rw [one_mul]
    exact (W.slot P r).common ..

variable (h : Matched W P P' d)
include h

omit [Length C] [Length.Complete C] in
theorem strip_eq (i : Bool) (a b : ℝ) :
    P.strip i a b = P'.strip i (d * a) (d * b) := by
  unfold Grid.Frame.strip
  refine congrArg _ (funext fun m => ?_)
  unfold Rail.part
  rw [h.high_eq, h.high_eq, mul_max_of_nonneg _ _ h.pos.le]

omit [Length C] [Length.Complete C] in
theorem write_eq (r : ℝ) (i : Bool) (a : ℝ) :
    (W.slot P r).write i a = (W.slot P' (d * r)).write i (d * a) :=
  (h.restricts r).write_eq (by rw [h.strip_eq, mul_add])

theorem cut_eq (f : Form Bool) (t : ℝ) :
    P.geo.cut (high f t) = P'.geo.cut (high f (d * t)) := by
  let l : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) := d⁻¹ • LinearMap.id
  have e (g : Form Bool) (b) :
      high (g.comp l) b = high g (d * b) := by
    ext x
    simp [l, le_inv_mul_iff₀ h.pos]
  rw [P.cut_of_pull P'.geo l, Comb.pull_high, e]
  intro m i a
  rw [e, P'.proj_ax, h.high_eq]

end Matched

lemma Print.matching
    {L : Layout G E} {ρ : L.palette →+* End Y} {k k' : G.Kind}
    {N N' : Net (E ⊕ Bool) Y} (h : Print W L ρ k N) (h' : Print W L ρ k' N')
    (a : Edge (E ⊕ Bool)) (d : ℝ)
    (hm : ∀ n, Matched W
      ((L.frame k n).along a.emb) ((L.frame k' n).along a.emb) d) :
    0 < d ∧
    (∀ r t, N.wr a r t = N'.wr a (d * r) (d * t)) ∧
    (∀ f : Form Bool, ∀ t,
      N.cut (high (f.comp (restrict a.emb)) t) = N'.cut (high (f.comp (restrict a.emb)) (d * t))) := by
  refine ⟨(hm 0).pos, fun r t => ?_, fun f t => ?_⟩
  · refine (h.wr ..).eq (h'.wr ..) (fun n => ?_)
    rw [W.net_wr, W.net_wr, (hm n).write_eq]
  · refine (h.cut ..).eq (h'.cut ..) (fun n => ?_)
    rw [W.net_geo, W.net_geo, ← Grid.Frame.onAxes_high, ← Grid.Frame.onAxes_high, (hm n).cut_eq]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus
