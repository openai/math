module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Concentration
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Skeleton
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.ActAPI

/-!
# The two cells

Cell 1: H¹ compact on the cut coast.
Cell 2: H² of the fiber of compact restriction.
-/
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cx

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Sea
open Sel La
open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

variable {p : ℕ} [Fact p.Prime]
attribute [local irreducible] Cx.fiber Pocket.bank Cx.H Cx.Hom.comp CxSh.Arrow.rg

private abbrev main (p : ℕ) [Fact p.Prime] :=
  (C p).signal.via (down p)

private abbrev action (σ : k p ≃+* k p) : (main p).Arrow (main p) where
  app A := (act σ A).C
  nat {_ B} f := (Pocket.Arrow.comp_C (act σ B) (map f).arrow).symm.trans
    ((congrArg Pocket.Arrow.C (nat σ f).symm).trans (Pocket.Arrow.comp_C ..))

private lemma step {S : Site} (X : Obs S) (A) (r : ℕ) (x) :
    X.iter (r+1) A x = X.phi A (X.iter r A x) := by
  exact DFunLike.congr_fun
    (@pow_succ' (AddMonoid.End (X.obj A)) inferInstance (X.phi A) r) x

private lemma iterate (σ : k p ≃+* k p) (A) (i) (r : ℕ) :
    (act (σ^r) A).C.H i = ((action σ).obs i).iter r A := by
  exact AddMonoidHom.ext (act_pow_H σ A r i)


private lemma commuteH {X Y Z W : Cx} {a : X ⟶ₖ Y} {b : Y ⟶ₖ Z}
    {c : X ⟶ₖ W} {d : W ⟶ₖ Z} (h : b.comp a = d.comp c)
    (i : ℤ) (x) : b.H i (a.H i x) = d.H i (c.H i x) := by
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Hom.comp_H, ← Hom.comp_H, h]

private lemma commuteIter {S : Site} (X Y : Obs S) (A) (f : X.obj A → Y.obj A)
    (h : ∀ x, f (X.phi A x) = Y.phi A (f x)) (r : ℕ) (x) :
    f (X.iter r A x) = Y.iter r A (f x) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [step,h,ih,step]

private theorem build {ℓ : ℕ}
    {Y : Signal (EtSite (Sp (G p)))} (e : (main p).Arrow Y)
    (b₁ : ∀ (n : ℕ) {A}, LisseMod (ℓ^n) A → Band (· = 1) (Y.obj A))
    (b₂ : ∀ (n : ℕ) {A}, LisseMod (ℓ^n) A → Band (· = 2) (e.fib.obj A))
    (t : Y.Arrow Y)
    (h : ∀ A, (e.app A).comp ((action (φk p)).app A) = (t.app A).comp (e.app A)) :
    Nonempty (Skeleton p ℓ) := by
  let v := e.fibEndo (action (φk p)) t h
  let c : (1:ℤ)+1=2 := rfl
  exact ⟨{
    C1 := t.obs 1
    C2 := v.obs 2
    good1 := fun n => t.good (b₁ n)
    good2 := fun n => v.good (b₂ n)
    d := fun A => fiber.δ (e.app A) c
    nat := fun f => fiber.naturality _ _ (e.nat f) c
    d_phi := fun A => fiber.naturality _ _ (h A) c
    e := fun A => (e.app A).H 1
    q := fun A => (fiber.π (e.app A)).H 2
    row := fun n {A} ha =>
      let s := fiber.les (e.app A)
      ⟨inj_of_exact_zero (s.mid 1) ((b₂ n ha).zero 1 (by decide)),
       s.right c, s.left c,
       surj_of_exact_zero (s.mid 2) ((b₁ n ha).zero 2 (by decide))⟩
    e_nat := fun f => commuteH (e.nat f) 1
    q_nat := fun f => commuteH (fiber.π_map _ _ (e.nat f)) 2
    e_iter := fun A r x => by
      rewrite [iterate]
      exact commuteIter ((action (φk p)).obs 1) (t.obs 1) A ((e.app A).H 1)
        (commuteH (h A) 1) r x
    q_iter := fun A r x => by
      rewrite [iterate]
      exact commuteIter (v.obs 2) ((action (φk p)).obs 2) A ((fiber.π (e.app A)).H 2)
        (commuteH (fiber.π_map _ _ (h A)) 2) r x
  }⟩

variable (K : (C p).Cut)

private abbrev small (A : SystemCoeff p) :=
  K.small.pack (K.site.pullAb (base A))

private abbrev tiny {A B : SystemCoeff p} (f : A.Hom B) :=
  K.small.packMap (K.site.pullAbHom (baseMap f))

private abbrev slope (A : SystemCoeff p) : (sea A).Arrow (small K A) :=
  K.res _

variable (σ : k p ≃+* k p) (s : K.U' ⟶ K.U')

private lemma move
    (sq : s ≫ K.u = K.u ≫ (sweep σ.toRingHom).main)
    (A : SystemCoeff p) :
    ∃ i : (small K A).Arrow (small K A),
      i.U.base = EtSite.map s ∧
      (∀ v, (i.L v).base = EtSite.map (Shore.spin σ.toRingHom)) ∧
      i.comp (slope K A) = (slope K A).comp (act σ A) := by
  obtain ⟨u,bu,eu⟩ := (slope K A).U.exists_over (K.site.isPull_pullAbArrow _)
    (EtSite.map s) ((slope K A).U.comp (act σ A).U) (by
      change (EtSite.map (sweep σ.toRingHom).main).comp (EtSite.map K.u) = (EtSite.map K.u).comp _
      rw [← EtSite.map_comp, ← EtSite.map_comp, sq])
  have tip (v) : K.small.tip v ≫ s = Shore.spin σ.toRingHom ≫ K.small.tip v := by
    rw [← cancel_mono K.u, Category.assoc, sq, ← Category.assoc, K.sq,
      Category.assoc, K.sq]
    exact (sweep σ.toRingHom).tip v
  have pp : (small K A).Pulling K.small.rim := pack_pulling _ _
  obtain ⟨i, rfl, l⟩ := pp.arrow_exists (M := small K A) u
    (fun _ => EtSite.map (Shore.spin σ.toRingHom)) fun v => by
      rw [bu, pp.base]; unfold Coast.rim
      rw [← EtSite.map_comp, ← EtSite.map_comp, tip]
  have pp' : (sea A).Pulling (C p).rim := pack_pulling _ _
  refine ⟨i,bu,l,pp'.arrow_ext eu fun v => ?_⟩
  rw [Pocket.Arrow.comp_L, Pocket.Arrow.comp_L, AbSh.Arrow.comp_base, AbSh.Arrow.comp_base,
    l, act_rim]
  change (Geom.id _).comp _ = _
  exact (Geom.id_comp _).trans (Geom.comp_id _).symm

private lemma rotate (sq : s ≫ K.u = K.u ≫ (sweep σ.toRingHom).main) :
    ∃ i : ∀ A, (small K A).Arrow (small K A),
      (∀ A, (slope K A).comp (act σ A) = (i A).comp (slope K A)) ∧
      (∀ {A B : SystemCoeff p} (f : A.Hom B),
        (i B).comp (tiny K f).arrow = (tiny K f).arrow.comp (i A)) := by
  choose i u l h using move K σ s sq
  refine ⟨i, fun A => (h A).symm, ?_⟩
  intro A B f
  have n : (slope K B).comp (map f).arrow = (tiny K f).arrow.comp (slope K A) :=
    K.res_nat (baseMap f)
  have e : ((i B).comp (tiny K f).arrow).comp (slope K A) =
      ((tiny K f).arrow.comp (i A)).comp (slope K A) := by
    rw [Pocket.Arrow.comp_assoc, Pocket.Arrow.comp_assoc, ← n, h,
      ← Pocket.Arrow.comp_assoc, h, Pocket.Arrow.comp_assoc, ← nat,
      ← Pocket.Arrow.comp_assoc, n, Pocket.Arrow.comp_assoc]
  have pb : (slope K A).U.IsPull := K.site.isPull_pullAbArrow _
  have pp : (small K A).Pulling K.small.rim := pack_pulling _ _
  refine pp.arrow_ext (pb.cancel ?_ (congrArg Pocket.Arrow.U e)) fun v => ?_
  · rw [Pocket.Arrow.comp_U, Pocket.Arrow.comp_U, AbSh.Arrow.comp_base, AbSh.Arrow.comp_base,
      u,u]
    exact (Geom.id_comp _).trans (Geom.comp_id _).symm
  · rw [Pocket.Arrow.comp_L, Pocket.Arrow.comp_L, AbSh.Arrow.comp_base, AbSh.Arrow.comp_base,
      l,l]
    exact (Geom.id_comp _).trans (Geom.comp_id _).symm

public theorem skeleton {ℓ : ℕ} [Fact ℓ.Prime] [BridgeTheory]
    [EtaleRealization.Finiteness] [EtaleRealization.AffineVanishing] [EtLocalBC.{0}]
    (ne : ℓ ≠ p) : Nonempty (Skeleton p ℓ) := by
  obtain ⟨K,s,sq⟩ := line_cut (φk p).toRingHom
  obtain ⟨i,h,n⟩ := rotate K (φk p) s sq
  let Y := (K.small.signal.via K.site).via (down p)
  let t : Y.Arrow Y := {
    app := fun A => (i A).C
    nat := fun {_ B} f => (Pocket.Arrow.comp_C (i B) (tiny K f).arrow).symm.trans
      ((congrArg Pocket.Arrow.C (n f)).trans (Pocket.Arrow.comp_C ..))
  }
  refine build (Y := Y) (K.edge.via (down p))
    (fun _ _ ha => K.small.concentrate ne K.aff ((ha.pull (down p)).pull K.site))
    (fun _ _ ha => K.concentrate ne (ha.pull (down p))) t ?_
  exact fun A =>
    (Pocket.Arrow.comp_C (slope K A) (act (φk p) A)).symm.trans
      ((congrArg Pocket.Arrow.C (h A)).trans (Pocket.Arrow.comp_C ..))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Sea
