module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Pair
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Lock
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Rich
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Top
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.ExtensionSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenySpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Realizes
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.ShortExact
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.TameExact
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Pulling
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.PullingAPI
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.LisseGen

/-!
# The prime-to-p step

Use only top-degree duality for finite lisse coefficients, in addition
to high vanishing; in particular we do not require product compatibility
of a trace between different sites.

* K: annihilation of ℓ-torsion by y implies y is divisible. Indeed
  roots of unity inject into the torsion extension on top cohomology,
  so split off as sheaves.
* C: every character on top compact cohomology of A[ℓ], when composed
  with the connecting map out of H²c(A), is evaluation at some
  y in the ℓ-torsion. Moreover for a nonzero character we get nonzero y.
  This also handles vanishing of H³c(A)[ℓ] after surjectivity of cap.
-/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights Depot Function

noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Away

open La Sel Elle

variable {p ℓ : ℕ} [Fact p.Prime]

private abbrev K (A : AGp (Sp (G p))) (ℓ : ℕ) := A.pocket.torsion ℓ
private abbrev ι (A : AGp (Sp (G p))) (ℓ : ℕ) := A.pocket.torsionι ℓ

variable {A D : AGp (Sp (G p))}

private lemma incl_killed (i : ℤ) (x : (K A ℓ).C.H i) (h : Tame A ℓ) :
    ℓ • hc (ι A ℓ) i x = 0 := by
  have := (h.exact.C.exact_mid i).apply_apply_eq_zero x
  rwa [← hc, hc_nsmul] at this

private lemma killed (i : ℤ) (x : (K A ℓ).C.H i) : ℓ • x = 0 := by
  have e : ℓ • Pocket.Hom.id (K A ℓ) = 0 :=
    Pocket.Hom.ext (AbSh.torsion_killed _ _) (fun _ => AbSh.torsion_killed _ _)
  change nsmulAddMonoidHom ℓ x = 0
  rw [← hc_nsmul, e]
  simp [hc]

variable {tr : Trace p}

private abbrev inv (tr : Trace p) (ℓ : ℕ) := tr.comp (hc (ι (GM p) ℓ) 3)

variable [Fact ℓ.Prime] (h : Rich tr) (top : Elle.Top p ℓ) (m : Tame (GM p) ℓ)
include h m

private lemma hit : ∃ x, inv tr ℓ x = Circ.frac ℓ 1 := by
  obtain ⟨x,k,e⟩ := h ℓ (NeZero.ne ℓ)
  obtain ⟨y,rfl⟩ := (m.exact.C.exact_mid 3 x).mp (by rw [← hc, hc_nsmul]; exact k)
  exact ⟨y,e⟩

include top
private lemma perfect (pulls : Pulls (K A ℓ)) (lisse : (K A ℓ).U.Lisse) :
    Bijective (fun w : (K A ℓ).Hom (K (GM p) ℓ) => (inv tr ℓ).comp (hc w 3)) :=
  (bijective_post (top.card m.pulls rfl) (hit h m) (killed 3)).comp
    (top.perfect pulls lisse (AbSh.torsion_killed _ _) m.pulls rfl)

variable (a : Tame A ℓ) {B : Biext A D}
include a

omit a h top m [Fact p.Prime] [Fact ℓ.Prime] in
private lemma comp_aux {M N : Coeff p} {f : M.Hom N} {r : N.Hom M} {i : ℤ}
    {t : M.C.H i →+ Circ}
    (hu : (t.comp (hc r i)).comp (hc f i) = t) :
    t.comp (hc (r.comp f) i) = t.comp (hc (.id M) i) := by
  rw [hc_comp, ← AddMonoidHom.comp_assoc, hu,hc_id,AddMonoidHom.comp_id]

private lemma split {y} (hy : ∀ x, ℓ • x = 0 → cap tr B x y = 0) (E : Skein B.flip y) :
    ∃ s : (K A ℓ).U.Hom E.G.pocket.U, E.p.pocket.U.comp s = (ι A ℓ).U := by
  let f := E.i.pocket.torsion ℓ
  let g := E.p.pocket.torsion ℓ
  have S := E.seq.pocket
  have t : Pocket.ShortExact f g :=
    ⟨S.U.torsion _ m.exact.U.surj, fun v => (S.L v).torsion _ (m.exact.L v).surj⟩
  obtain ⟨u,hu⟩ := Circ.factor (hc f 3) (inv tr ℓ) (by
    intro x hx
    obtain ⟨z,rfl⟩ := (t.C.exact_left (show (2 : ℤ)+1=3 from rfl) x).mp hx
    rw [inv, AddMonoidHom.comp_apply, ← hc_nat t S _ (ι _ _) (ι _ _) rfl rfl]
    exact (cap_eq tr B y E (hc (ι A ℓ) 2 z)).symm.trans (hy _ (incl_killed 2 z a)))
  obtain ⟨r,rfl⟩ := (perfect h top m (t.pulling m.pulls a.pulls)
    (t.U.lisse m.lisse a.lisse)).2 u
  have e : r.comp f = .id _ := (perfect h top m m.pulls m.lisse).1 (comp_aux hu)
  obtain ⟨s,hs⟩ := t.U.split_of_retract r.U (congrArg Pocket.Hom.U e)
  exact ⟨(ι E.G ℓ).U.comp s, congrArg ((ι A ℓ).U.comp ·) hs⟩

variable [ExtensionCriteria] [Etale (ker A ℓ).alg.π] (hb : DualPair A D B.pic)
include hb

private lemma divide (y : D.ratPt) (hy : ∀ x, ℓ • x = 0 → cap tr B x y = 0) :
    ∃ z, ℓ • z = y := by
  obtain ⟨E⟩ := skein_exists B.flip y
  obtain ⟨s,hs⟩ := split h top m a hy E
  obtain ⟨c,hc⟩ := Realizes.exists_realization s
  exact ExtensionCriteria.divide hb (NeZero.ne ℓ) y E c ((hc.post E.p).ext (.ι A ℓ) hs)

private lemma realize (u : (K A ℓ).C.H 3 →+ Circ) :
    ∃ y, ℓ • y = 0 ∧ (y = 0 → u = 0) ∧
      ∀ x : HC A 2, cap tr B x y = u (a.exact.C.δ (j := 3) rfl x) := by
  obtain ⟨w,hw⟩ := (perfect h top m a.pulls a.lisse).2 u
  let r := (ι (GM p) ℓ).comp w
  have e : (inv tr ℓ).comp (hc w 3) = tr.comp (hc r 3) := by
    rw [hc_comp,inv,AddMonoidHom.comp_assoc]
  rw [hw.symm.trans e]
  obtain ⟨c,hc'⟩ := Realizes.exists_realization r.U
  obtain ⟨y,hy,hc,lift⟩ := ExtensionCriteria.realize hb (NeZero.ne ℓ) c
  refine ⟨y,hy,fun hz => ?_,fun x => ?_⟩
  · have := r.sameBase
    have : r = 0 := a.pulls.injective_U _ (hc'.unique .zero (hc hz))
    simp [this,Flat.hc]
  · obtain ⟨E⟩ := skein_exists B.flip y
    obtain ⟨s,hs,hcs⟩ := lift E
    have eq := hc_nat a.exact E.seq.pocket r s.pocket (.id _)
      (a.pulls.injective_U _ (((Realizes.ι A ℓ).post s).unique (hc'.post E.i) hcs))
      (by rw [← AGp.comp_pocket,hs]; rfl)
      (j := 3) rfl x
    rw [hc_id,AddMonoidHom.id_apply] at eq
    rw [AddMonoidHom.comp_apply,cap_eq tr B y E,eq]

private lemma lock [AddGroup.FG D.ratPt] :
    Lock (cap tr B) (cap tr B) (nsmulAddMonoidHom ℓ) (nsmulAddMonoidHom ℓ) := by
  have comm (x : HC A 2) (y : D.ratPt) :
      cap tr B (ℓ • x) y = cap tr B x (ℓ • y) := by rw [map_nsmul,map_nsmul]; rfl
  refine Lock.of_ker comm ?_ (Lock.ker_of_detect comm
    (fun y => ⟨ℓ,NeZero.ne ℓ,y,rfl⟩) (divide h top m a hb))
  intro x hx
  have hz : a.exact.C.δ (j := 3) rfl x = 0 := Circ.eq_zero _ (fun u => by
    obtain ⟨y,hy,-,he⟩ := realize h top m a hb u
    rw [← he,hx y hy])
  obtain ⟨x,rfl⟩ := (a.exact.C.exact_right _ x).mp hz
  exact ⟨x,by rw [← hc,hc_nsmul]⟩

private lemma high_three (hs : Surjective (cap tr B))
    (x : (K A ℓ).C.H 3) : hc (ι A ℓ) 3 x = 0 := by
  apply Circ.eq_zero
  intro u
  obtain ⟨y,-,hy,he⟩ := realize h top m a hb (u.comp (hc (ι A ℓ) 3))
  have hz : y = 0 := Circ.eq_zero _ (fun v => by
    obtain ⟨z,rfl⟩ := hs v
    rw [he,AddMonoidHom.comp_apply,hc,
      (a.exact.C.exact_left _).apply_apply_eq_zero,map_zero])
  exact DFunLike.congr_fun (hy hz) x

private lemma high (hs : Surjective (cap tr B)) (i : ℤ) (hi : 3 ≤ i)
    (x : HC A i) (hx : ℓ • x = 0) : x = 0 := by
  obtain ⟨x,rfl⟩ := (a.exact.C.exact_mid i x).mp (by rw [← hc,hc_nsmul]; exact hx)
  rcases hi.eq_or_lt with rfl|hi
  · exact high_three h top m a hb hs x
  · have := top.vanish a.pulls a.lisse (AbSh.torsion_killed _ _) hi
    rw [Subsingleton.elim x 0,map_zero]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Away

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Away

open La Sel Elle

public theorem step {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [ExtensionCriteria] [IsogenyTheory] [TopTheory] [TameTheory]
    (hp : ℓ ≠ p) {tr : Trace p} (h : Rich tr)
    {A D : AGp (Sp (G p))} {B : Biext A D} (hb : DualPair A D B.pic) [AddGroup.FG D.ratPt] :
    Lock (cap tr B) (cap tr B) (nsmulAddMonoidHom ℓ) (nsmulAddMonoidHom ℓ)
      ∧ (Surjective (cap tr B) → ∀ i : ℤ, 3 ≤ i → ∀ x : HC A i, ℓ • x = 0 → x = 0) := by
  have c := (Nat.coprime_primes Fact.out Fact.out).mpr hp.symm
  have e : IsUnit (ℓ : Γ(Sp (G p), ⊤)) := by
    have h' : IsUnit (ℓ : ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr c.symm
    have := h'.map ((Scheme.ΓSpecIso (CommRingCat.of (G p))).inv.hom.comp
      (algebraMap (ZMod p) (G p)))
    rwa [map_natCast] at this
  have : Etale (ker A ℓ).alg.π := MorphismProperty.of_isPullback (isKernel_ι _).pb
    (IsogenyTheory.etale_mul hb.left.smooth ℓ e)
  have t := TopTheory.top hp
  have m := TameTheory.gm c
  have a := TameTheory.abVar hb.left c
  exact ⟨lock h t m a hb, high h t m a hb⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat.Away
