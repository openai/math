module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Scroll.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SeeSawAffine


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {S K : Type} [CommRing S] [Field K]
variable {ι : Type} [Fintype ι]
variable {W : WeierstrassCurve K}

namespace Ratio

theorem integral : AlgebraicGeometry.IsIntegral (sm W).space.scheme.left :=
  inferInstanceAs <| AlgebraicGeometry.IsIntegral (smSpace W).scheme.left

attribute [local instance] integral

variable (W) in
abbrev η : (sm W).pts (sm W).space.ff := (sm W).space.eta

variable {F : Type} [Field F] [Algebra K F]

/-- t(v−x)/t(v) generically, including only the factors through w. -/
def part (x : (sm W).pts K) (w : (sm W).pts F) : (sm W).space.ff :=
  (spot (w - (sm W).extend K F x)).factorAt (η W - (sm W).extend K _ x) /
  (spot w).factorAt (η W)

structure Normalized (x : ι → (sm W).pts K) (y z : (sm W).pts K) (α : K)
    (g : (sm W).space.ff) : Prop where
  ne : g ≠ 0
  test {S F : Type} [CommRing S] [IsLocalRing S] [Algebra K S] [Field F] [Algebra K F]
    (v : (sm W).pts S) (i : S →ₐ[K] (sm W).space.ff) (generic : (sm W).mapPts i v = η W)
    (j : S →ₐ[K] F) [IsLocalHom j.toRingHom] (w : (sm W).pts F) (e : (sm W).mapPts j v = w) :
    ∃ u : Sˣ, g = i u * ((∏ l, part (x l) w) / part y w) ∧
      (w = 0 → j u = 1) ∧ (w = (sm W).extend K F z → j u = algebraMap K F α)

end Ratio

attribute [local instance] Ratio.integral

/-- α is the ratio for ∑ [xᵢ] − [y] − (n−1)[0]. The local-ring tests include
every stalk; at each the cleared function must extend and be a unit with prescribed
residues 1 at 0 and α at z. -/
def Ratio (x : ι → (sm W).pts K) (y z : (sm W).pts K) (α : K) : Prop :=
  ∃ g, BSD.P8.Contact.Ratio.Normalized x y z α g

namespace Ratio
section
variable {x : ι → (sm W).pts K} {y z : (sm W).pts K} {α β : K} {g h : (sm W).space.ff}

theorem Normalized.compare (a : Normalized x y z α g) (b : Normalized x y z β h)
    {F : Type} [IsLocalRing S] [Algebra K S] [Field F] [Algebra K F]
    (v : (sm W).pts S) (i : S →ₐ[K] (sm W).space.ff) (gen : (sm W).mapPts i v = η W)
    (j : S →ₐ[K] F) [IsLocalHom j.toRingHom] (w : (sm W).pts F) (e : (sm W).mapPts j v = w) :
    ∃ u : S, i u = g / h ∧ (w = 0 → j u = 1) ∧
      (w = (sm W).extend K F z → algebraMap K F α = j u * algebraMap K F β) := by
  obtain ⟨s,sg,s0,sz⟩ := a.test v i gen j w e
  obtain ⟨t,th,t0,tz⟩ := b.test v i gen j w e
  let u : S := ↑(s / t)
  have r : (s : S) = u * t := by simp [u, div_eq_mul_inv]
  refine ⟨u,(eq_div_iff b.ne).mpr (by rw [sg,th,r,map_mul,mul_assoc]), fun hw => ?_, fun hw => ?_⟩
  · rw [← mul_one (j u), ← t0 hw, ← map_mul, ← r, s0 hw, t0 hw]
  · rw [← sz hw, ← tz hw, ← map_mul, ← r]

theorem Normalized.unique [W.IsElliptic]
    (a : Normalized x y z α g) (b : Normalized x y z β h) : g = h ∧ α = β := by
  let X := (sm W).space
  obtain ⟨φ,e⟩ := Sch.exists_func_of_regular (x := g/h) (by
    intro p
    let j := IsScalarTower.toAlgHom K (X.stalk p) (IsLocalRing.ResidueField (X.stalk p))
    have : IsLocalHom j.toRingHom :=
      inferInstanceAs <| IsLocalHom (IsLocalRing.residue _)
    obtain ⟨u,r,-⟩ := a.compare b (X.localPt p) (X.stalkFF p) (X.map_stalkFF p) j _ rfl
    exact ⟨_,r⟩)
  have : (sm W).IsAV := .of_iso (upgrade _)
  obtain ⟨c,rfl⟩ := Sch.onlyScalars_of_point X (0 : (sm W).pts K) φ
  rw [Sch.eval_algebraMap] at e
  have loc (w : (sm W).pts K) : (w = 0 → c = 1) ∧ (w = z → α = c * β) := by
    let p := X.support w
    obtain ⟨k,d,r,hk⟩ := Sch.exists_map_localPt_of_eq (rfl : X.support w = p)
    let j : X.stalk p →ₐ[K] K := ⟨k,DFunLike.congr_fun d⟩
    have : IsLocalHom j.toRingHom := hk
    obtain ⟨u,eu,r⟩ := a.compare b (X.localPt p) (X.stalkFF p) (X.map_stalkFF p) j w r
    rw [show u = algebraMap _ _ c from X.stalkFF_injective p (by rw [eu, AlgHom.commutes,e]),
      AlgHom.commutes, GS.extend_self] at r
    exact r
  obtain rfl := (loc 0).1 rfl
  exact ⟨(div_eq_one_iff_eq b.ne).mp (e.symm.trans (map_one _)),
    ((loc z).2 rfl).trans (one_mul _)⟩

theorem unique [W.IsElliptic] (a : Ratio x y z α) (b : Ratio x y z β) : α = β :=
  (a.choose_spec.unique b.choose_spec).2

end

variable {x : (sm W).pts K}

lemma eta_ne (hx : x ≠ 0) (z : (sm W).pts K) :
    η W ≠ (sm W).extend K _ z := by
  intro e
  have h : 𝟙 (sm W).space = (GS.Var.const z).mor := Sch.hom_ext_eta e
  have p (w : (sm W).pts K) : w = (sm W).extend K K z :=
    congrArg (fun f : (sm W).space ⟶ (sm W).space => f.onPts K w) h
  exact hx ((p x).trans (p 0).symm)

lemma eta_aff (hx : x ≠ 0) : Aff (η W) := by simpa using eta_ne hx 0

lemma eta_sub (hx : x ≠ 0) : Aff (η W - (sm W).extend K _ x) := by
  rw [aff_iff]
  exact sub_ne_zero.mpr (eta_ne hx x)

end Ratio

abbrev ContactRatio (n : ℕ) [NeZero n] (x y : (sm W).pts K) : K → Prop :=
  Ratio (fun _ : ZMod n => x) y y

namespace Scroll

open Ratio

variable (Q : Scroll W) {x : ι → (sm W).pts K} {y : (sm W).pts K}

lemma sum_extend (e : ∑ i, x i = y) (S : Type) [CommRing S] [Algebra K S] :
    ∑ i, (sm W).extend K S (x i) = (sm W).extend K S y := by rw [← map_sum, e]

variable [Algebra K S] {F : Type} [Field F] [Algebra K F]

lemma map_on {v : (sm W).pts S} {c} {p : (sm W).pts K}
    (h : On ((sm W).extend K S p) v c) (j : S →ₐ[K] F) {w} (m : (sm W).mapPts j v = w) :
    On ((sm W).extend K F p) w c := by
  rw [← m, ← (sm W).mapPts_extend j p]
  exact h.map _ _

lemma spec_stamp {v : (sm W).pts S} {c : ι → Tabs} {d} (e : ∑ i, x i = y)
    (h : ∀ i, On ((sm W).extend K S (x i)) v (c i)) (g : On ((sm W).extend K S y) v d)
    (j : S →ₐ[K] F) {w} (m : (sm W).mapPts j v = w) :
    j (Q.stamp (fun i => (sm W).extend K S (x i)) ((sm W).extend K S y) v c d) =
      (Q.stamp (fun i => (sm W).extend K F (x i)) ((sm W).extend K F y) w c d : F) := by
  rw [← m]
  simp_rw [← (sm W).mapPts_extend j]
  exact Q.map_stamp (sum_extend e S) h g _ _

lemma spot_neg_extend (p : (sm W).pts K) :
    spot (- (sm W).extend K F p) = spot (-p) := by
  rw [← map_neg]; exact spot_map _ _ _

lemma loss_eta (hy : Aff y) (p : (sm W).pts K) (w : (sm W).pts F)
    (h : On ((sm W).extend K _ p) (η W) (sight ((sm W).extend K F p) w)) :
    ((sight ((sm W).extend K F p) w).loss ((sm W).extend K _ p) (η W) :
      (sm W).space.ff) = part p w := by
  have a : Aff (η W - (sm W).extend K _ p) :=
    aff_iff.mpr (sub_ne_zero.mpr (eta_ne hy.ne p))
  have neg : (sight ((sm W).extend K F p) w).neg =
      spot (- (sm W).extend K (sm W).space.ff p) :=
    (spot_neg_extend p).trans (spot_neg_extend p).symm
  rw [Tabs.loss, neg, Flag.loss_spot, div_one, Units.val_div_eq_div_val,
      h.diff.loss_val a, h.point.loss_val (eta_aff hy.ne)]
  rfl

theorem entry_ratio (e : ∑ i, x i = y) (hy : Aff y) (z : (sm W).pts K) :
    Ratio x y z (Q.entry x y z) := by
  refine ⟨Q.entry (fun i => (sm W).extend K _ (x i)) ((sm W).extend K _ y) (η W),
    Units.ne_zero _, ?_⟩
  intro S F _ _ _ _ _ v i gen j _ w m
  let c (p) := sight ((sm W).extend K F p) w
  have o (p) : On ((sm W).extend K S p) v (c p) :=
    on_residue j.toRingHom ((sm W).mapPts_extend j p) m
  refine ⟨Q.stamp (fun l => (sm W).extend K S (x l)) ((sm W).extend K S y) v
    (fun l => c (x l)) (c y), ?_, ?_⟩
  · have g (p) := map_on (o p) i gen
    rw [Q.spec_stamp e (fun l => o (x l)) (o y) i gen,
        Q.entry_product (sum_extend e _) (fun l => g (x l)) (g y),
        Units.val_mul, Units.val_div_eq_div_val, Units.coe_prod]
    unfold c
    simp_rw [loss_eta hy _ w (g _)]
  rw [Q.spec_stamp e (fun l => o (x l)) (o y) j m]
  change (w = 0 → (Q.entry (fun l => (sm W).extend K F (x l))
    ((sm W).extend K F y) w : F) = 1) ∧ _
  constructor
  · rintro rfl; rw [Q.entry_zero (sum_extend e _), Units.val_one]
  · rintro rfl; exact (Q.map_entry e _ _ _).symm

theorem contactRatio {n : ℕ} [NeZero n] {p : (sm W).pts K} (e : n • p = y) (hy : Aff y) :
    ContactRatio n p y (Q.stampAt n p y y (spot (y - p))) := by
  have hp : Aff p := aff_iff.mpr (fun h => hy.ne (by rw [← e,h,smul_zero]))
  have := Q.entry_ratio (sum_repeat e) hy y
  unfold entry at this
  simp_rw [sight_of_aff hp hy, sight_of_aff hy hy, sub_self, spot_zero] at this
  exact this

end Scroll
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
