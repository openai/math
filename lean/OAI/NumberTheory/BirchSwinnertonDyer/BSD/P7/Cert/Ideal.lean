module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert.Frame

/-!
# Encoding omissions on lines

If an observation's fibers project bijectively to lines of direction
k in the front words, k reducing mod π to the i-th unit vector, it can be read
omitting just the i-th word while preserving front-prefix
partitions. We change
basis to k in that position (preserving prefixes), and renumber the tail by
using representatives of the fibers on the new coordinate-zero cross-section.

For the ideal observations we build the common frame on D applied to the original
v and spares: discard the low trim digits, keep all the higher layers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert

section
variable {p : Radix} {d L : ℕ} {α τ : Type}

/-- Through any a, all points in its class are parametrized bijectively by t,
front position equal to v + kt. -/
def Lines (pos : α → Front p d L) (o : Obs α) (k : Front p d L) : Prop :=
  ∀ a, ∃ (e : {b // o a b} ≃ p.W L) (v : Front p d L),
    ∀ b : {b // o a b}, pos b = v + e b • k

/-- Change of basis straightening the lines. -/
lemma Lines.axis (F : Frame p α d L τ) {o : Obs α} {k : Front p d L}
    (h : Lines F.front o k) (i : Fin d)
    (hk : ∀ j, p.t L ∣ k j - (if j = i then 1 else 0)) :
    ∃ g : Equiv.Perm (Front p d L), Tri g ∧ Lines (g.symm ∘ F.front) o (Pi.single i 1) := by
  let f (v : Front p d L) := v + v i • (k - Pi.single i 1)
  have hf : Tri f := by
    intro v w m h j
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.single_apply]
    rw [add_sub_add_comm, add_sub_cancel_left, ← sub_mul, pow_succ]
    exact mul_dvd_mul (h i) (hk j)
  have hadd (v : Front p d L) (t : p.W L) :
      f (v + t • Pi.single i 1) = f v + t • k := by
    simp only [f, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_smul, smul_sub]
    abel
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf.injective)
  refine ⟨g,hf,fun a => ?_⟩
  obtain ⟨e,v,hv⟩ := h a
  refine ⟨e,g.symm v,fun b => g.injective ?_⟩
  change g (g.symm _) = f _
  rw [g.apply_symm_apply, hv, hadd, show f (g.symm v) = v from g.apply_symm_apply _]

lemma Lines.on_axis {v : α → Front p d L} {o : Obs α} {i : Fin d}
    (h : Lines v o (Pi.single i 1)) :
    (∀ a, ∃ b, o a b ∧ v b i = 0) ∧
    ∀ a b, o a b → (v a i = v b i → a = b) ∧ ∀ j, j ≠ i → v a j = v b j := by
  constructor
  · intro a
    obtain ⟨e,x,hx⟩ := h a
    refine ⟨_, (e.symm (-x i)).property, ?_⟩
    rw [hx]
    simp
  · intro a b hab
    obtain ⟨e,x,hx⟩ := h a
    rw [show v a = _ from hx ⟨a,o.refl _⟩, show v b = _ from hx ⟨b,hab⟩]
    constructor
    · intro he
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, add_right_inj] at he
      exact congrArg Subtype.val (e.injective he)
    · intro j hj
      simp [hj]

/-- Observation given by all but one front word in straightened coordinates
and a modified tail (tail of the representative where that word is zero). -/
lemma Lines.encoded [Fintype τ] [DecidableEq τ]
    (F : Frame p α d L τ) {o : Obs α} {k : Front p d L}
    (h : Lines F.front o k) (i : Fin d)
    (hk : ∀ j, p.t L ∣ k j - (if j = i then 1 else 0)) :
    Obs.DigitEncoded (F.code (p.standard 0)) (time 0) o (slots 0 i)ᶜ := by
  obtain ⟨g,hg,hl⟩ := h.axis F i hk
  let v := g.symm ∘ F.front
  have hl' : Lines v o (Pi.single i 1) := hl
  obtain ⟨hz,hu⟩ := hl'.on_axis
  choose r hr hr0 using hz
  have he (a b : α) : o a b ↔
      (∀ j, j ≠ i → v a j = v b j) ∧ F.tail (r a) = F.tail (r b) := by
    constructor
    · intro hab
      have eq : r a = r b :=
        (hu _ _ (o.trans (o.symm (hr a)) (o.trans hab (hr b)))).1 (by rw [hr0, hr0])
      exact ⟨(hu a b hab).2, congrArg F.tail eq⟩
    · rintro ⟨hv,ht⟩
      have eq : r a = r b := by
        refine F.inj _ _ (g.symm.injective ?_) ht
        change v _ = v _
        funext j
        by_cases hj : j = i
        · rw [hj, hr0, hr0]
        · rw [← (hu _ _ (hr a)).2 j hj, ← (hu _ _ (hr b)).2 j hj, hv j hj]
      exact o.trans (hr a) (by rw [eq]; exact o.symm (hr b))
  let F' : Frame p α d L τ := {
    front := v
    tail := F.tail ∘ r
    inj a b hv ht :=
      (hu _ _ ((he a b).mpr ⟨fun _ _ => congrFun hv _,ht⟩)).1 (congrFun hv _)
    card := F.card
  }
  refine ⟨?_,F'.code (p.standard 0),fun a b => (he a b).trans (F'.compl_slots_iff _ i a b).symm,
    fun t a b => (F'.prefix_tri _ F hg (fun a => (g.apply_symm_apply _).symm)
      0 (.inr rfl) t a b).symm⟩
  intro j k heq
  rw [Finset.mem_compl, Finset.mem_compl]
  exact mt (time_slots _ _ _ heq.symm)

/-- To use front coordinates `pos`, they need to be uniformly distributed;
it suffices to lift translations. -/
lemma frame_of_translations [Finite α] (pos : α → Front p d L)
    (h : ∀ v, ∃ e : Equiv.Perm α, ∀ a, pos (e a) = pos a + v)
    {m : ℕ} (hc : Nat.card α = p.q ^ (d*L+m)) :
    ∃ F : Frame p α d L (Fin m), F.front = pos := by
  choose e he using h
  let out : α ≃ Front p d L × {a // pos a = 0} :=
    (Equiv.sigmaFiberEquiv pos).symm.trans <|
      (Equiv.sigmaCongrRight (fun v => (e (-v)).subtypeEquiv
        (q := fun a => pos a = 0) (fun a => by
          rw [he, ← sub_eq_add_neg, sub_eq_zero]))).trans (Equiv.sigmaEquivProd _ _)
  have hb : Nat.card {a // pos a = 0} = Nat.card (Fin m → Fin p.q) := by
    rw [Nat.card_congr out, Nat.card_prod, pow_add] at hc
    have hd : Nat.card (Front p d L) = p.q ^ (d*L) := by
      rw [Nat.card_fun, p.card, Nat.card_fin, pow_mul']
    rw [hd] at hc
    simpa [Nat.card_fun] using (Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos p.q) _) hc)
  obtain ⟨z⟩ := Finite.card_eq.mp hb
  exact ⟨{
    front := pos
    tail a := z (out a).2
    inj _ _ hv ht := out.injective (Prod.ext hv (z.injective ht))
    card := by simpa
  },rfl⟩

end

variable {p : Plan} {n : ℕ}
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {S : Source p n Y} {g : Bip (Fin p.N) (Fin p.r) Y Z (p.nearErr n)}
variable (G : Near S g)

local notation "b" => p.b n
local notation "s" => p.short n
local notation "U" => Front p.toRadix p.N s
local notation "t" => p.trim n

def pos (a : p.Active n) : U :=
  fun i => (p.standard t).high s
    (G.spread.D (p.red (p.b_le_M n) ∘ a.1, a.2.2) i)

lemma short_le : s ≤ b := Nat.sub_le _ _

lemma high (x y : p.W b) :
    (p.standard t).high s (x + p.t b ^ t * y) =
      (p.standard t).high s x + p.red short_le y := by
  have h : t + s ≤ b := by rw [add_comm, p.short_add]
  have e : p.t b ^ t = p.wd b (p.standard t).val := (map_pow _ _ _).symm
  rw [e, (p.standard t).high_add_mul h]

lemma raw_translation (w : Fin p.N → p.W b) :
    ∃ x, G.spread.D x = (p.t b ^ t) • w := by
  choose x hx using G.spread.D_surj
  refine ⟨∑ i, w i • x i, ?_⟩
  rw [map_sum]
  simp_rw [map_smul, hx]
  funext i
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

lemma translations (v : U) :
    ∃ e : Equiv.Perm (p.Active n), ∀ a, pos G (e a) = pos G a + v := by
  choose w hw using fun i => p.red_surj short_le (v i)
  obtain ⟨x,hx⟩ := raw_translation G w
  choose z hz using fun i => p.red_surj (p.b_le_M n) (x.1 i)
  refine ⟨Equiv.addRight (z,0,x.2), fun a => funext fun i => ?_⟩
  have e : (p.red (p.b_le_M n) ∘ (a.1 + z), a.2.2 + x.2) =
      (p.red (p.b_le_M n) ∘ a.1, a.2.2) + x :=
    Prod.ext (funext fun j => by simp [hz]) rfl
  change (p.standard t).high s (G.spread.D (p.red (p.b_le_M n) ∘ (a.1 + z), a.2.2 + x.2) i) = _
  rw [e, map_add, hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, high, hw]
  rfl

/-- Direction of the lines in pos (via the augmented lattice). -/
def dir (y : Fin p.N × Y) : U :=
  p.red short_le ∘ G.spread.k y

lemma pos_decode (y : Fin p.N × Y) (a : p.Active n) (m : p.W b) :
    pos G (S.decode y (S.refShift y) (G.spread.aug y) a m) =
    pos G a + p.red short_le m • dir G y := by
  let c := S.decode y (S.refShift y) (G.spread.aug y) a m
  have h : (p.red (p.b_le_M n) ∘ c.1, c.2.2) =
      (p.red (p.b_le_M n) ∘ a.1, a.2.2) +
      m • (p.red (p.b_le_M n) ∘ S.col y, G.spread.aug y) :=
    Prod.ext (funext fun j => by simp [c, Source.decode]) rfl
  funext i
  rw [pos, h, map_add, map_smul, G.spread.D_aug, smul_comm,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, high, Pi.smul_apply, smul_eq_mul, map_mul]
  rfl

lemma pos_lines (y : Fin p.N × Y) : Lines (pos G) (G.ideal y) (dir G y) := by
  intro a
  refine ⟨G.fileFiber y a, pos G (G.file y a).1, ?_⟩
  rintro ⟨x,hx⟩
  change G.file y a = G.file y x at hx
  change pos G x = _ + p.red short_le (S.m y x.1) • _
  rw [← pos_decode, hx, Near.file, S.decode_report]

theorem ideal : G.IdealCert := by
  let m := p.T n - p.N * s
  have hm : p.N * s + m = p.T n := by
    apply Nat.add_sub_of_le
    apply (Nat.mul_le_mul_left p.N short_le).trans
    rw [Plan.N, Plan.T, add_mul, two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (p.b_le_M n))
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  obtain ⟨F,hF⟩ := frame_of_translations (pos G) (translations G)
    (m := m) (by rw [hm, p.card_active])
  refine ⟨Slot p.N s (Fin m), inferInstance, inferInstance,
    F.code (p.standard 0), time 0, slots 0,
    by simpa [Slot], disjoint_slots _, fun i => by simp [card_slots], fun y => ?_⟩
  refine Lines.encoded F (by rw [hF]; exact pos_lines G y) y.1 ?_
  intro j
  have h := map_dvd (p.red short_le) (G.spread.parity y j)
  simpa [dir, apply_ite] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Cert
