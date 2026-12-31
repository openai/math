module

public import OAI.NumberTheory.Langlands.RankedLimit
public import OAI.NumberTheory.Langlands.Price.Mass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.SmallKernel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Tint.Arch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Incoming
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Tint preserves approximate joint epimorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open CategoryTheory Limits Filter UpperHalfPlane
open LatticeModifications Replay ArithmeticGeometry.Langlands.Slot
open scoped Ac

variable {C C' : Ac.{0}} [Abel C]
    {M : Type} {X Y : C}

private theorem block (hs : Splits C) (F : AF C C') (f : Mor X Y)
    {W : C'} (g : Mor (F Y) W) (e : F.map f ≫ₐ g = 0) :
    ∃ u, g = F.map f.range.proj ≫ₐ u := by
  obtain ⟨r,hr⟩ := hs _ f.factor_epic
  have z : F.map f.range.incl ≫ₐ g = 0 := by
    rw [← Mor.aid_seq f.range.incl, ← hr, Mor.seq_assoc, f.factor_incl,
      F.map_seq, Mor.seq_assoc, e, Mor.seq_zero]
  obtain ⟨t, ht⟩ := hs _ f.range.proj_epic
  obtain ⟨v,-,h⟩ := f.range.short.left_of_right_split t ht
  have h' := congrArg (fun b => F.map b ≫ₐ g) h
  simp only [F.map_add, Mor.add_seq, F.map_seq, Mor.seq_assoc, z, Mor.seq_zero,
    zero_add, F.map_aid, Mor.aid_seq] at h'
  exact ⟨_,h'.symm⟩

variable {D : TriCat.{0}} {q : Price D} {d : ℝ}
variable [Measured C] [LengthComplete C]

open scoped Topology

private theorem rows (f : M → Mor X Y)
    (gen : ∀ U, (∀ i, (f i).range ≤ U) → U = ⊤)
    {ε : ℝ} (epos : 0 < ε) :
    ∃ s : Finset M, len C (bipro.desc (fun i : s => f i)).range.quot ≤ ε := by
  classical
  let v (s : Finset M) := s.sup fun i => (f i).range
  have mon : Monotone v := fun _ _ h => Finset.sup_mono h
  let : SupConvergenceClass (Sb Y) := RankMetric.supConvergenceClass _
  have h := (continuous_rk.tendsto _).comp (tendsto_atTop_iSup mon)
  rw [gen _ (fun i => le_iSup_of_le ({i} : Finset M) (by simp [v])), Sb.rk_top] at h
  obtain ⟨s,hs⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ epos))).exists
  change len C Y - ε < (len C).sb (v s) at hs
  refine ⟨s, ((len C).quot_anti ?_).trans
    (show len C (v s).quot ≤ ε by linarith [(len C).sb_add_quot (v s)])⟩
  exact Finset.sup_le fun i hi => le_trans (by rw [bipro.incl_desc])
    (Mor.range_seq_le (bipro.incl _ (⟨i,hi⟩ : (s : Finset M))) _)

set_option backward.isDefEq.respectTransparency.types false in
private theorem entry_rows (hs : Splits C) (F : AF C D.ac)
    (rates : ∀ X, q.Icc 0 0 (D.unpack (F X)) ∧ q.mass (D.unpack (F X)) ≤ d * len C X)
    (dpos : 0 < d)
    (f : M → Mor X Y)
    (gen : ∀ U, (∀ i, (f i).range ≤ U) → U = ⊤) :
    Entry q (fun m => (F.map (f m)).untri) := by
  refine ⟨(rates _).1.1, (rates _).1.1, fun ε epos => ?_⟩
  obtain ⟨s,h⟩ := rows f gen (div_pos epos dpos)
  refine ⟨s,fun {Z} g killed => ?_⟩
  change ∀ m ∈ s, F.map (f m) ≫ₐ (g : Mor _ (D.pack Z)) = 0 at killed
  let b := bipro.desc fun i : s => f i
  have z : F.map b ≫ₐ (g : Mor _ (D.pack Z)) = 0 := by
    unfold b
    rw [← Mor.aid_seq (bipro.desc _), ← bipro.total, Mor.sum_seq, F.map_sum, Mor.sum_seq]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Mor.seq_assoc, bipro.incl_desc, F.map_seq, Mor.seq_assoc, killed i i.prop, Mor.seq_zero]
  obtain ⟨u,fac⟩ := block hs F b _ z
  change g = (F.map b.range.proj).untri ≫ u.untri at fac
  erw [fac]
  exact (q.rk_comp_le_right ..).trans ((q.rk_le_source ..).trans ((q.r_le_mass ..).trans
    ((rates _).2.trans ((le_div_iff₀' dpos).mp h))))

namespace Tint
variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S} [W.Sound]
    (T : Tint W D)

theorem entry [LengthComplete W.C] (rates : T.Rates q d) (dpos : 0 < d)
    {x y : K} (f : M → W.arr x y)
    (gen : ∀ U, (∀ i, (f i).range ≤ U) → U = ⊤)
    {A B : D} (i : T.obj x ≅ A) {a : M → (A ⟶ B)}
    (showing : T.Shows i f a) :
    Entry q a := by
  obtain ⟨j,e⟩ := showing
  refine (entry_rows (fun _ => Stock.Sound.split _) T.enter
      (T.rates_enter rates) dpos f gen).iso (T.exposed x ≪≫ i) (T.exposed y ≪≫ j) ?_
  intro m
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, T.arrives, Category.assoc,
    Category.assoc, e]
