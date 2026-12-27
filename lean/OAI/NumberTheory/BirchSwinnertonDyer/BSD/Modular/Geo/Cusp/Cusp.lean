module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskTag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Tuple
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Fresh

/-!
# A disk model at every cusp
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E

variable {q : Nat.Primes}
  {Ω : Type} [NormedField Ω] [IsUltrametricDist Ω]
  [NormedAlgebra (Cp q) Ω] [CompleteSpace Ω]

namespace Cusp

private structure Tiny (q : Nat.Primes) (Ω : Type) [NormedField Ω]
    [NormedAlgebra (Cp q) Ω] where
  x : Ω
  small : ‖x‖ < 1
  trans : Transcendental (Cp q) x

namespace Tiny

private abbrev ev (u : Tiny q Ω) : DiskFrac q →ₐ[Cp q] Ω :=
  DiskFrac.eval u.x u.small u.trans

private lemma motion (u v : Tiny q Ω)
    (f : Disk q →ₐ[Cp q] Disk q) (g : DiskFrac q →ₐ[Cp q] DiskFrac q)
    (compat : ∀ x, g (algebraMap (Disk q) _ x) = algebraMap _ _ (f x))
    (hb : ∀ x, ‖f x‖ ≤ ‖x‖)
    (h : Disk.eval u.x u.small (f Disk.X) = v.x) (z : DiskFrac q) :
    u.ev (g z) = v.ev z := by
  have d := Disk.eq_eval v.x v.small ((Disk.eval _ u.small).comp f)
    (fun x => le_trans (Disk.norm_eval_le ..) ((hb _).trans x.norm_le_one)) h
  have b (x : Disk q) : u.ev (g (algebraMap _ _ x)) = v.ev (algebraMap _ _ x) := by
    rw [compat,ev,ev,DiskFrac.eval_disk,DiskFrac.eval_disk]
    exact DFunLike.congr_fun d x
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective (Disk q) z
  simp only [map_div₀,b]

private def power (u : Tiny q Ω) (n : ℕ) [NeZero n] : Tiny q Ω where
  x := u.x ^ n
  small := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) u.small (NeZero.ne _)
  trans := u.trans.pow (NeZero.pos _)

private lemma dilate (u : Tiny q Ω) (n : ℕ) [NeZero n] (z : DiskFrac q) :
    u.ev (DiskFrac.dilate n z) = (u.power n).ev z :=
  motion _ _ _ _ (DiskFrac.dilate_disk n)
    (fun x => (Disk.norm_dilate n x).le)
    (by rw [Disk.dilate_X,map_pow, Disk.eval_X]; rfl) z

private lemma rotate (u v : Tiny q Ω) (c : ℂˣ) (hc : ‖atPlace q c‖ ≤ 1)
    (h : v.x = algebraMap _ _ (atPlace q c) * u.x) (z : DiskFrac q) :
    u.ev (DiskFrac.rotate c hc z) = v.ev z :=
  motion _ _ _ _ (DiskFrac.rotate_disk c hc) (Disk.norm_rotate_le c hc)
    (by rw [Disk.rotate_X,map_mul,Disk.eval_X,AlgHom.commutes,h]) z

private lemma eval_J (u : Tiny q Ω) (d : ℕ) [NeZero d] :
    u.ev (algebraMap _ _ (J q d)) = (u.power d).ev (algebraMap _ _ (J q 1)) := by
  rw [← dilate, IsScalarTower.algebraMap_apply _ (Disk q) (DiskFrac q) (J q d),
    IsScalarTower.algebraMap_apply _ (Disk q) (DiskFrac q) (J q 1),
    DiskFrac.dilate_disk,J_dilate q d]

private lemma eval_pos (u : Tiny q Ω) (f : DiskPos q) :
    u.ev (algebraMap _ _ f) = Disk.eval u.x u.small (algebraMap _ (Disk q) f) := by
  rw [IsScalarTower.algebraMap_apply _ (Disk q),ev,DiskFrac.eval_disk]

private lemma eval_small (u : Tiny q Ω) :
    ‖u.ev (algebraMap _ _ (J q 1))‖ < 1 := by
  rw [eval_pos]
  exact Disk.eval_small u.x u.small ⟨_,DiskPos.center_zero.mp (J_center ..)⟩

private lemma solve_unique (b : Ω) (hb : ‖b‖ < 1) :
    ∃! x : Ω, ∃ h : ‖x‖ < 1, Disk.eval x h (algebraMap _ (Disk q) (J q 1)) = b :=
  Disk.solve (J q 1) (by rw [J_coeff_d]; exact isUnit_one) b
    (by rw [J_coeff_zero]; simpa)

private lemma solve (b : Ω) (hb : ‖b‖ < 1) (ht : Transcendental (Cp q) b) :
    ∃ u : Tiny q Ω, u.ev (algebraMap _ _ (J q 1)) = b := by
  obtain ⟨x,hx,e⟩ := (solve_unique (q := q) b hb).exists
  have tr : Transcendental (Cp q) x := by
    rw [trans_iff] at *
    intro a ha
    have hn : ‖a‖ < 1 := by rwa [ha,norm_algebraMap'] at hx
    rw [Disk.eval_scalar x hx hn ha.symm] at e
    exact ht _ e.symm
  exact ⟨⟨x,hx,tr⟩,by rw [eval_pos]; exact e⟩

private lemma solve_d [IsAlgClosed Ω] (b : Ω) (hb : ‖b‖ < 1)
    (ht : Transcendental (Cp q) b) (d : ℕ) [NeZero d] :
    ∃ u : Tiny q Ω, u.ev (algebraMap _ _ (J q d)) = b := by
  obtain ⟨⟨t,ht,tr⟩,e⟩ := solve b hb ht
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos d)
  have hx : ‖x‖ < 1 :=
    lt_of_not_ge fun h => ht.not_ge (by rw [norm_pow]; exact one_le_pow₀ h)
  exact ⟨⟨x,hx,fun ha => tr (ha.pow d)⟩, (eval_J _ d).trans e⟩

private lemma unique (u v : Tiny q Ω)
    (h : u.ev (algebraMap _ _ (J q 1)) = v.ev (algebraMap _ _ (J q 1))) :
    u.x = v.x :=
  (solve_unique _ v.eval_small).unique
    ⟨u.small,(u.eval_pos _).symm.trans h⟩ ⟨v.small,(v.eval_pos _).symm⟩

end Tiny

variable {U : Level} {k : Khat} {d : ℕ}

variable [Algebra ℂ Ω] [IsScalarTower ℂ (Cp q) Ω]

private lemma separate (w : Width U (includeG k) d)
    (hw : ∀ n, Width U (includeG k) n → d ∣ n)
    (u v : Tiny q Ω)
    (h : ∀ f, u.ev (w.disk q f) = v.ev (w.disk q f)) :
    u.x = v.x := by
  have : NeZero d := ⟨w.pos.ne'⟩
  have hd : v.x ^ d = u.x ^ d :=
    Tiny.unique (v.power d) (u.power d) (by
      rw [← Tiny.eval_J,← Tiny.eval_J,← w.disk_j_inv q,map_inv₀,map_inv₀,h])
  obtain ⟨c,hc,e⟩ := roots_scalar w.pos hd
  have hn : c ≠ 0 := by rintro rfl; simp [NeZero.ne] at hc
  let ζ := Units.mk0 c hn
  have hb : ‖atPlace q ζ‖ ≤ 1 := by
    by_contra! g
    apply (one_lt_pow₀ g w.pos.ne').ne
    rw [← norm_pow, ← map_pow, show (ζ:ℂ)^d = 1 from hc,map_one,norm_one]
  have rot (f : E U) : DiskFrac.rotate ζ hb (w.disk q f) = w.disk q f :=
    u.ev.injective ((u.rotate v ζ hb (by rw [from_arch]; exact e) _).trans (h f).symm)
  have one : ζ = 1 := w.rigid hw hc (fun f => by
    rw [← w.complexLaur_disk q, ← DiskFrac.complexLaur_rotate ζ hb, rot])
  change v.x = algebraMap _ _ (ζ:ℂ) * u.x at e
  simpa [one] using e.symm

variable [IsAlgClosed Ω]

private lemma realize_wide
    (φ : E U →ₐ[ℂ] Ω) (h : 1 < ‖φ (j U)‖) :
    ∃ (n : ℕ) (k : Khat) (w : Width U (includeG k) n) (u : Tiny q Ω),
      ∀ f, φ f = u.ev (w.disk q f) := by
  obtain ⟨n,hn,le⟩ := U.exists_principal_le
  have : NeZero n := ⟨hn⟩
  have tr : Transcendental (Cp q) (φ (j U))⁻¹ := by
    apply trans_iff.mpr
    intro a e
    obtain ⟨b,rfl⟩ := (atPlace q).surjective a
    rw [from_arch] at e
    apply trans_iff.mp ((projects_j U).trans φ) (b⁻¹)
    rw [map_inv₀,← e,inv_inv]
  obtain ⟨u,eu⟩ := Tiny.solve_d _ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h) tr n
  obtain ⟨π,eπ⟩ := exists_lift le φ
  let V := Level.principal n
  have w (k) : Width V (includeG k) n := Width.principal le_rfl k
  let ψ := (u.ev.restrictScalars ℂ).comp ((w 1).disk q)
  have hj : π (j V) = ψ (j V) := by
    rw [← pull_j le,eπ,pull_j]
    apply inv_injective
    change _ = (u.ev ((w 1).disk q (j V)))⁻¹
    rw [←map_inv₀ u.ev,Width.disk_j_inv,eu]
  have he : π.comp (pull le_top) = ψ.comp (pull le_top) :=
    top_ext _ _ (by simp only [AlgHom.comp_apply,pull_j]; exact hj)
  obtain ⟨g,hg,e⟩ := conjugate le_top V.top_le_normalizer π ψ (DFunLike.congr_fun he)
  obtain ⟨k,rfl⟩ := (⊤ : Level).le_range hg
  refine ⟨n,k,(w k).mono le,u,fun f => ?_⟩
  rw [← eπ,e,← Width.disk_pull]
  refine congrArg u.ev ?_
  apply (w 1).equal_disk
  rw [eval_deck_int,one_mul]
  exact (w k).disk_q _ _

variable (q)

/-- At any point with `|j|>1`, there is a disk model realizing it.
The map from disk arguments (small, transcendental) to points is
injective. In addition the image of `j` satisfies the Gauss test and
its inverse comes from the positive disk, reducing to zero at center. -/
public theorem model (φ : E U →ₐ[ℂ] Ω) (h : 1 < ‖φ (j U)‖) :
    ∃ ψ : E U →ₐ[ℂ] DiskFrac q,
      Fresh q (ψ (j U)) ∧
      (∃ g : DiskPos q, DiskPos.center g = 0 ∧ algebraMap _ _ g = (ψ (j U))⁻¹) ∧
      (∃ (x : Ω) (hx : ‖x‖ < 1) (tx : Transcendental (Cp q) x),
        ∀ f, φ f = DiskFrac.eval x hx tx (ψ f)) ∧
      ∀ (x : Ω) hx tx (y : Ω) hy ty,
        (∀ f, DiskFrac.eval x hx tx (ψ f) = DiskFrac.eval y hy ty (ψ f)) → x = y := by
  obtain ⟨n,k,wn,u,e⟩ := realize_wide (q := q) φ h
  obtain ⟨d,w,hw⟩ := Width.exists_minimal U k
  have : NeZero d := ⟨w.pos.ne'⟩
  refine ⟨w.disk q,w.fresh q,⟨_,J_center ..,(w.disk_j_inv q).symm⟩,?_,
    fun x hx tx y hy ty => separate w hw ⟨x,hx,tx⟩ ⟨y,hy,ty⟩⟩
  obtain ⟨m,rfl⟩ := hw n wn
  have : NeZero m := ⟨right_ne_zero_of_mul wn.pos.ne'⟩
  exact ⟨_,(u.power m).small,(u.power m).trans,fun f =>
    (e f).trans ((congrArg u.ev (w.disk_mul m q f)).trans (u.dilate m _))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Cusp
