module

public import OAI.Geometry.Langlands.EF.Currency.Parallel
import OAI.Geometry.Langlands.EF.FS.FastSum
import OAI.Geometry.Langlands.EF.Currency.Soft

/-!
# Identity when collecting rows

The r independent rows give a Soft identity. Taking the slots in
those rows as data, in each group the parallel gates have a packing–
unpacking bijection on nonzero contributions to value, because
correct bin annotation ensures all slots have room.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template

-- Sums by unique matching of nonzero entries.
private lemma by_match {A B : Type} {f : A → ℤ} {g : B → ℤ} (R : A → B → Prop)
    (h : ∀ i j, R i j → f i = g j)
    (l : ∀ i, f i ≠ 0 → ∃! j, R i j) (r : ∀ j, g j ≠ 0 → ∃! i, R i j) :
    ∑ᶠ i, f i = ∑ᶠ j, g j := by
  choose a ha using fun i hi => (l i hi).exists
  choose b hb using fun j hj => (r j hj).exists
  exact FS.sum_inv_pair a b
    (fun i hi => ⟨h i _ (ha i hi), fun hj => (r _ hj).unique (hb ..) (ha i hi)⟩)
    (fun j hj => ⟨(h _ j (hb j hj)).symm, fun hi => (l _ hi).unique (ha ..) (hb j hj)⟩)

namespace Pattern.Batch.Rig

variable {V D J : Type} {p : Pattern V D J} {U m : ℕ} {ε : ℝ}
    {a : p.Batch U ε m} {r d : ℕ} {x : D → ℕ} (g : Rig a r x) (u : Pegs x)

section

variable (c : p.Bin U) (s : Shift d)

private abbrev Raw (V J : Type) (r m U : ℕ) :=
  MetaRows r m × (Fin r → Strings (fun _ : Links V J => m*U))

private def coef (w : Raw V J r m U) : ℤ :=
  iv (a.Check c s w.1) *
    ∏ᶠ i, ∏ᶠ v, (a.ticket (w.1 i)).gates.table v (g.slice u i) (paired (w.2 i))

private def Matches (z : Strings (scale (r*m) c.widths)) (w : Raw V J r m U) : Prop :=
  a.Check c s w.1 ∧ ∀ e,
    (g.codec c e).unpack (z e) = (w.1, fun i => w.2 i e) ∧
    (g.codec c e).pack (w.1, fun i => w.2 i e) = z e

variable [Finite V]

private lemma matched {z w} (h : g.Matches c s z w) :
    ∏ᶠ v, (g.gates c s).table v u (paired z) = g.coef u c s w := by
  unfold coef
  rw [show iv _ = 1 from ite_eq_left h.1, one_mul, FS.prod_comm (ι := Fin r)]
  refine finprod_congr fun v => ?_
  let t := g.decode c (paired z)
  have hw e b : t e b = (w.1, fun i => w.2 i e) := (h.2 e).1
  have hm : metadata v t = w.1 := congrArg Prod.fst (hw ..)
  have valid : g.Valid c s v (paired z) t := by
    unfold Valid
    rw [hm]
    refine ⟨h.1, fun e b _ => ?_⟩
    rw [hw]
    exact ⟨rfl, (h.2 e).2⟩
  change g.localEntry _ _ _ _ _ t = _
  rw [localEntry, show iv _ = 1 from ite_eq_left valid, one_mul, hm]
  have hs i : slots t i = paired (w.2 i) :=
    funext fun e => funext fun b => congrArg (fun x => x.2 i) (hw e b)
  simp_rw [hs]

private lemma match_packed [Nonempty V] {z}
    (h : ∏ᶠ v, (g.gates c s).table v u (paired z) ≠ 0) :
    ∃! w, g.Matches c s z w := by
  let t := g.decode c (paired z)
  obtain ⟨o⟩ := ‹Nonempty V›
  have hv v : g.Valid c s v (paired z) t := g.valid_of_ne c (FS.ne_of_prod_ne h v)
  let μ := metadata o t
  have hm v : metadata v t = μ :=
    ((hv v).2 (.inr (o,v)) true rfl).1.symm.trans
      ((hv o).2 (.inr (o,v)) false rfl).1
  let y i e := (t e false).2 i
  have hw e : t e false = (μ, fun i => y i e) :=
    Prod.ext (((hv _).2 e false rfl).1.trans (hm _)) rfl
  refine ⟨(μ, y), ⟨(hv o).1, fun e => ⟨hw e, ?_⟩⟩, fun w hw' => ?_⟩
  · exact (congrArg _ (hw e).symm).trans ((hv _).2 e false rfl).2
  · have h' e := (hw'.2 e).1.symm.trans (hw e)
    have h1 := congrArg Prod.fst (h' (.inr (o,o)))
    refine Prod.ext h1 (funext fun i => funext fun e => ?_)
    have h2 := congrArg (fun x => x.2 i) (h' e)
    exact h2

omit [Finite V] in
private lemma match_raw (hr : 0 < r*m) {w} (h : g.coef u c s w ≠ 0) :
    ∃! z, g.Matches c s z w := by
  have check : a.Check c s w.1 := by
    by_contra hn
    exact h (by simp [coef, hn])
  refine ⟨(fun e => (g.codec c e).pack (w.1, fun i => w.2 i e)),
    ⟨check, fun e => ⟨?_, rfl⟩⟩, fun z hz => funext fun e => (hz.2 e).2.symm⟩
  apply Codec.inverse
  · change r*m + a.total w.1 e ≤ _
    rw [scale, check.2, mul_comm (_*_) (_+_), add_mul, two_mul]
    have : a.total w.1 e < a.total w.1 e / (r*m) * (r*m) + (r*m) :=
      Nat.lt_div_mul_add hr
    omega
  · intro i
    exact (a.ticket _).padded (FS.ne_of_prod_ne (right_ne_zero_of_mul h) i) e

lemma value [Finite J] [Nonempty V] (hr : 0 < r*m) :
    (g.gates c s).value u =
      ∑ᶠ μ, iv (a.Check c s μ) * ∏ᶠ i, (a.ticket (μ i)).gates.value (g.slice u i) := by
  calc
    _ = ∑ᶠ w, g.coef u c s w := by_match (g.Matches c s)
      (fun _ _ => g.matched u c s) (fun _ => g.match_packed u c s)
      (fun _ => g.match_raw u c s hr)
    _ = _ := by
      rw [FS.sum_prod_type]
      refine finsum_congr fun μ => ?_
      simp only [coef, Gates.value, FS.prod_sum, FS.mul_sum]

end

private lemma slice_wire :
    wireId u = ∏ᶠ i, wireId (g.slice u i) := by
  by_cases h : ∀ e, u e false = u e true
  · have v i : wireId (g.slice u i) = 1 :=
      ite_eq_left (fun e => congrArg (fun z => g.cut e z i) (h e))
    rw [wireId, ite_eq_left h]
    simp [v]
  · rw [wireId, ite_eq_right h]
    symm
    by_contra hn
    apply h
    intro e
    refine g.inj e (funext fun i => ?_)
    have m := FS.ne_of_prod_ne hn i
    unfold wireId at m
    split at m
    · rename_i eq
      exact eq e
    · contradiction

lemma identity [Finite V] [Finite J] [Nonempty V] (hr : 0 < r*m)
    (hd : ∀ μ : MetaRows r m, level (a.totalShift μ) < 2^d) :
    Soft (fun t : p.Bin U × Shift d => offset t.2) (wireId u)
      (fun t => (g.gates t.1 t.2).value u) := by
  classical
  have existsCode (μ : MetaRows r m) : ∃ t : p.Bin U × Shift d, a.Check t.1 t.2 μ := by
    have e := hd μ
    unfold level at e
    refine ⟨((a.fits μ).round hr, BitVec.ofNatLT (a.totalShift μ).1 (by omega),
      BitVec.ofNatLT (a.totalShift μ).2 (by omega)), Prod.ext rfl rfl, fun _ => rfl⟩
  choose code hc using existsCode
  rw [g.slice_wire]
  refine (Soft.prod (fun i => a.identity (g.slice u i))).coarsen code
    (fun μ => (hc μ).1.symm) (fun t => ?_)
  rw [g.value u _ _ hr]
  refine finsum_congr fun μ => ?_
  have iff : a.Check t.1 t.2 μ ↔ code μ = t := by
    constructor
    · rintro ⟨es, ew⟩
      have b := (hc μ).1.symm.trans es
      have b1 := congrArg Prod.fst b
      have b2 := congrArg Prod.snd b
      exact Prod.ext (Bin.ext (funext fun e => ((hc μ).2 e).trans (ew e).symm))
        (Prod.ext (BitVec.toNat_inj.mp b1) (BitVec.toNat_inj.mp b2))
    · rintro rfl
      exact hc μ
  rw [iv]
  split
  · rename_i h; rw [ite_eq_left (iff.mp h), one_mul]
  · rename_i h; rw [ite_eq_right (mt iff.mpr h), zero_mul]

end Pattern.Batch.Rig

end OAI.Geometry.Langlands.EF.Currency
