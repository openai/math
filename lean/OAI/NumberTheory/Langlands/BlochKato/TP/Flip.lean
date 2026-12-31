module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.SelfRead
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.OpDelta
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Opposite identifications via two disjoint marks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function

variable {R : Type} [Ring R]

namespace DC

theorem Short.δ_flip {A B C D E F G N : DC R}
    {ab : A ⟶d B} {bc : B ⟶d C}
    {de : D ⟶d E} {ef : E ⟶d F}
    {ad : A ⟶d D} {dg : D ⟶d G}
    {be : B ⟶d E} {en : E ⟶d N}
    (cf : C ⟶d F) (gn : G ⟶d N)
    (top : Short ab bc) (mid : Short de ef)
    (left : Short ad dg) (center : Short be en)
    (ae : ∀ x, be.f (ab.f x) = de.f (ad.f x))
    (bf : ∀ x, cf.f (bc.f x) = ef.f (be.f x))
    (dn : ∀ x, en.f (de.f x) = gn.f (dg.f x))
    (bijC : Bijective cf.f) (bijG : Bijective gn.f)
    {i j : ℤ} (h : i+1 = j) (x : E.H i)
    (u : C.H i) (v : G.H i)
    (hu : cf.H i u = ef.H i x) (hv : gn.H i v = en.H i x) :
    top.δ i j h u = -left.δ i j h v := by
  obtain ⟨e,he,de0,rfl⟩ := E.exists_cls x
  obtain ⟨c,hc⟩ := bijC.2 (ef.f e)
  obtain ⟨b,hb,rfl⟩ := top.surj (show (C.p i) c = c from bijC.1 (by rw [← cf.p_f, hc, ef.homog he]))
  have dc : C.d (bc.f b) = 0 := bijC.1 (by rw [← cf.d_f, hc, ef.d_f, de0, map_zero, map_zero])
  obtain ⟨a,ha,hab⟩ := top.lift (homog_d _ h hb) (by rw [← bc.d_f, dc])
  obtain ⟨d,hd,hde⟩ := mid.lift (y := e - be.f b)
    (by rw [map_sub, he, be.homog hb]) (by rw [map_sub, ← bf, hc, sub_self])
  have hn : gn.f (dg.f d) = en.f e := by rw [← dn, hde, map_sub, center.zero hb, sub_zero]
  have dz : G.d (dg.f d) = 0 := bijG.1 (by rw [← gn.d_f, hn, en.d_f, de0, map_zero, map_zero])
  have ha' : A.p j (-a) = -a := by rw [map_neg, ha]
  have had : ad.f (-a) = D.d d := mid.inj (ad.homog ha') (homog_d _ h hd) (by
    rw [← de.d_f, hde, map_sub, de0, zero_sub, be.d_f, ← ae, map_neg, hab, map_neg])
  have eq : u = C.cls i (bc.f b) := (cf.quasi_of_bijective bijC i).1 (by
    rw [hu, ef.H_cls _ de0, cf.H_cls _ dc, hc])
  have eq' : v = G.cls i (dg.f d) := (gn.quasi_of_bijective bijG i).1 (by
    rw [hv, en.H_cls _ de0, gn.H_cls _ dz, hn])
  rw [eq, eq', top.δ_cls _ _ h ha hb hab, left.δ_cls _ _ h ha' hd had, cls_neg, neg_neg]

end DC

namespace Studio.Fabric

open DC

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K L M : Set D} {d e f g a b : D}

theorem Pierce.flip (p : F.Pierce K L a) (q : F.Pierce K M b) (crt : F.CRT a b)
    (ad : d+a = e) (bd : d+b = f) (eb : e+b = g)
    (eg : e ≤ g) (fg : f ≤ g)
    {i j : ℤ} (ij : i+1 = j) (x : (F.slot K g).H i)
    {y : (F.slot L e).H i} {z : (F.slot M f).H i}
    (hy : (F.up L eg).H i y = (F.res p.sub _).H i x)
    (hz : (F.up M fg).H i z = (F.res q.sub _).H i x) :
    F.delta K L d e i j y = -F.delta K M d f i j z := by
  have fa : f+a = g := by rw [← bd, add_right_comm, ad, eb]
  rw [(p.row ad).delta_eq ij, (q.row bd).delta_eq ij]
  refine Short.δ_flip _ _ _ (p.row fa).short _ (q.row eb).short ?_ ?_ ?_ ?_ ?_ ij x _ _ hy hz
  · intro v; rw [up_up, up_up]
  · intro v; rw [res_up]
  · intro v; rw [res_up]
  · exact (crt.symm.waive.cut (Set.singleton_subset_iff.mpr p.mem)).bij_of eg eb.ge
  · exact (crt.waive.cut (Set.singleton_subset_iff.mpr q.mem)).bij_of fg fa.ge

/-- Identify H¹ via an exactly-fitting cut, residue, and a disjoint width change to enter H⁰
at a chosen twist. -/
structure Bounce (F : Fabric R D) (K L : Set D) (d e f : D) : Prop where
  row : F.Row K L d e
  down : Bijective (F.delta K L d e 0 1)
  fee : e ≤ f
  paid : Bijective ((F.up L fee).H 0)
  cast : Bijective (F.castH L f)

namespace Bounce

variable (h : F.Bounce K L d e f)

/-- Taking polar part. -/
def pol (h : F.Bounce K L d e f) : F.W f ≃ₗ[R] (F.slot L e).H 0 :=
  (LinearEquiv.ofBijective _ h.cast).trans (LinearEquiv.ofBijective _ h.paid).symm

/-- Taking polar part and then residue. -/
def jump (h : F.Bounce K L d e f) : F.W f ≃ₗ[R] (F.slot K d).H 1 :=
  h.pol.trans (LinearEquiv.ofBijective _ h.down)

theorem up_pol (x) : (F.up L h.fee).H 0 (h.pol x) = F.castH L f x :=
  (LinearEquiv.ofBijective _ h.paid).apply_symm_apply _

theorem delta_pol (x) : F.delta K L d e 0 1 (h.pol x) = h.jump x := rfl

/-- pol intertwines all operators on this cut. -/
theorem pol_op (v : F.Op F L 0) (x) :
    h.pol (F.selfRead v f x) = (v.diag e).H 0 (h.pol x) := by
  apply h.paid.1
  rw [h.up_pol, castH_selfRead h.cast, ← h.up_pol]
  exact square_H (v.map_up h.fee h.fee _ _) _ _

/-- Jump intertwines scalar operators. -/
theorem jump_op (p : F.Pos) (v : F.Op F ∅ 0) (x) :
    h.jump (F.selfRead v f x) = (v.every K d).H 1 (h.jump x) := by
  rw [← delta_pol, ← delta_pol, ← selfRead_cut (p.castEmpty _) h.cast (Set.empty_subset _),
    pol_op]
  exact (v.every_delta h.row h.row rfl _).symm

/-- Two jumps the same up to sign, for marks in reverse order. -/
theorem flip (h' : F.Bounce K M d g f)
    (p : F.Pierce K L a) (q : F.Pierce K M b) (crt : F.CRT a b)
    (da : d+a = e) (db : d+b = g) (ef : e+b = f) (x) :
    h.jump x = - h'.jump x :=
  p.flip q crt da db ef h.fee h'.fee rfl (F.castH K f x) (h.up_pol x) (h'.up_pol x)

/-- Compare two jumps by increasing to a common twist. -/
theorem match_cut (h' : F.Bounce K L d e g)
    {t : D} (ft : f ≤ t) (gt : g ≤ t)
    (inj : Injective ((F.up L ft).H 0)) (x y)
    (eq : (F.up L ft).H 0 (F.castH L f x) = (F.up L gt).H 0 (F.castH L g y)) :
    h.jump x = h'.jump y := by
  rw [← delta_pol, ← delta_pol]
  congr 1
  apply h.paid.1
  apply inj
  rw [up_pol, eq, ← h'.up_pol]
  exact square_H (fun z => by rw [up_up, up_up]) _ _

end Bounce

end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
