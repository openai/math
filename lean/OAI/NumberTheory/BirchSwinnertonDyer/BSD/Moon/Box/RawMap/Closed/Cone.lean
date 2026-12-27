module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.RawCone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RawOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGFiber

/-!
# The mapping cone
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B C : Box X} {u : A.raw B} {i : ℤ}

namespace RawMap.Closed

variable (cu : u.Closed 0)

/-- The raw cone. Stalk `DG.Hom.Cone`; commutes strictly with pullback. -/
@[instance_reducible]
def cone : Box X where
  stalk x := (cu.hom x).Cone
  Gl _ f s := A.Gl f (fun y => (s y).1) ∧ B.Gl f (fun y => (s y).2)
  law := {
    bdd := by
      obtain ⟨i,hi⟩ := A.bdd
      obtain ⟨j,hj⟩ := B.bdd
      exact ⟨min (i-1) j, fun x =>
        DG.Hom.Cone.ge _ ((hi x).mono (by omega)) ((hj x).mono (by omega))⟩
    gl_zero _ f := ⟨A.gl_zero f, B.gl_zero f⟩
    gl_add _ _ _ _ h k := ⟨h.1.add k.1, h.2.add k.2⟩
    gl_neg _ _ _ h := ⟨h.1.neg, h.2.neg⟩
    gl_d _ _ _ h := ⟨h.1.d.neg, (u.gl h.1).add h.2.d⟩
    gl_part _ _ _ h i := ⟨h.1.part (i+1), h.2.part i⟩
    gl_res _ _ _ h _ g := ⟨h.1.res g, h.2.res g⟩
    descent _ f _ l := ⟨A.descent f (l.mono fun _ _ h => h.1),
      B.descent f (l.mono fun _ _ h => h.2)⟩
    realize _ f P k y x :=
      A.realize f (fun y a => ∀ b, P y (a,b)) (fun _ g eg s hs =>
        B.realize (g ≫ f) (fun z b => P (g z) (s z,b)) (fun _ j ej t ht =>
          k (j ≫ g) (ej.comp eg) _ ⟨hs.res j, ht⟩)) y x.1 x.2
    sep _ f s hs P k y e :=
      hs.1.sep (fun y => (s y).2 = 0 → P y) (fun _ g eg a =>
        (hs.2.res g).sep (fun z => P (g z)) (fun _ j ej b =>
          k (j ≫ g) (ej.comp eg) fun w => Prod.ext (a (j w)) (b w)))
        y (congrArg Prod.fst e) (congrArg Prod.snd e)
  }

def coneIn : B.raw cu.cone :=
  raw.ofHom (fun x => (cu.hom x).coneIn) (fun _ f _ h => ⟨A.gl_zero f,h⟩)

def coneFst : cu.cone.raw A :=
  raw.ofHom (fun x => (cu.hom x).coneFst) (fun _ _ _ h => h.1)

theorem closed_coneIn : cu.coneIn.Closed 0 := raw.closed_ofHom ..
theorem closed_coneFst : cu.coneFst.Closed 1 := raw.closed_ofHom ..

@[simp] theorem coneIn_apply (x b) : cu.coneIn x b = (0,b) := rfl
@[simp] theorem coneFst_apply (x c) : cu.coneFst x c = c.1 := rfl

theorem hom_coneIn (x) : cu.closed_coneIn.hom x = (cu.hom x).coneIn := by
  ext; rfl

theorem hom_coneFst (x) : cu.closed_coneFst.hom x = (cu.hom x).coneFst := by
  ext; rfl

def coneS : cu.cone.raw B :=
  raw.ofDeg (i:=0) (fun _ c => c.2) (fun _ _ _ => rfl)
    (fun x _ _ d =>
      (((DG.Hom.Cone.deg_iff (cu.hom x)).mp d).2.cast (add_zero _).symm))
    (fun _ _ _ h => h.2)

def coneT : A.raw cu.cone :=
  raw.ofDeg (i:=-1) (fun _ a => (a,0))
    (fun _ _ _ => Prod.ext rfl (add_zero _).symm)
    (fun x _ _ d => (DG.Hom.Cone.deg_iff (cu.hom x)).mpr
      ⟨d.cast (by omega), DG.deg_zero ..⟩)
    (fun _ f _ h => ⟨h,B.gl_zero f⟩)

@[simp] theorem coneS_apply (x c) : cu.coneS x c = c.2 := rfl
@[simp] theorem coneT_apply (x a) : cu.coneT x a = (a,0) := rfl

theorem deg_coneS : (cu.cone.raw B).Deg 0 cu.coneS := raw.deg_ofDeg ..
theorem deg_coneT : (A.raw cu.cone).Deg (-1) cu.coneT := raw.deg_ofDeg ..

theorem d_coneS : (cu.cone.raw B).d cu.coneS = -(u.comp cu.coneFst) := by
  refine raw.ext' fun x c => ?_
  rw [raw.d_apply, DG.iHom.d_apply, (raw.deg_iff.mp cu.deg_coneS x).odd]
  change (B.stalk x).d c.2 - (u x c.1 + (B.stalk x).d c.2) = -(u x c.1)
  abel

theorem d_coneT : (A.raw cu.cone).d cu.coneT = cu.coneIn.comp u := by
  refine raw.ext' fun x a => ?_
  rw [raw.d_apply, DG.iHom.d_apply, (raw.deg_iff.mp cu.deg_coneT x).odd]
  change (cu.hom x).Cone.d (a,0) - -((A.stalk x).d a,0) = (0,u x a)
  apply Prod.ext
  · exact sub_self _
  · change u x a + (B.stalk x).d 0 - -0 = u x a
    simp

theorem rawCone : RawCone u cu.coneIn cu.coneFst where
  cu := cu
  cv := cu.closed_coneIn
  cw := cu.closed_coneFst
  zero := by rfl
  split := ⟨_,_,cu.deg_coneS,cu.deg_coneT,rfl,rfl,
    raw.ext' (fun _ c => Prod.ext (add_zero c.1) (zero_add c.2)),cu.d_coneS,cu.d_coneT⟩

include cu in
theorem exists_rawCone : ∃ (C : Box X) (v : B.raw C) (w : C.raw A), RawCone u v w :=
  ⟨_,_,_,cu.rawCone⟩

theorem pull_cone (f : Y ⟶ X) : pull f cu.cone = (cu.rp f).cone := rfl

theorem rp_coneIn (f : Y ⟶ X) : Box.rp f cu.coneIn = (cu.rp f).coneIn := rfl

theorem rp_coneFst (f : Y ⟶ X) : Box.rp f cu.coneFst = (cu.rp f).coneFst := rfl

/-! ## Functoriality in a commuting square -/

variable {A' B' : Box X} {u' : A'.raw B'} (cu' : u'.Closed 0)

/-- Diagonal on the two summands (parity twist on the first). -/
def coneMap (a : A.raw A') (b : B.raw B') : cu.cone.raw cu'.cone :=
  cu'.coneT.comp (((A.raw A').odd a).comp cu.coneFst) +
    cu'.coneIn.comp (b.comp cu.coneS)

theorem coneMap_apply (a : A.raw A') (b : B.raw B') (x c) :
    cu.coneMap cu' a b x c =
      ((A.raw A').odd a x c.1, b x c.2) :=
  Prod.ext (add_zero _) (zero_add _)

variable {a : A.raw A'} {b : B.raw B'}

theorem deg_coneMap (da : (A.raw A').Deg i a) (db : (B.raw B').Deg i b) :
    (cu.cone.raw cu'.cone).Deg i (cu.coneMap cu' a b) :=
  ((raw.deg_comp cu'.deg_coneT
      (raw.deg_comp ((DG.deg_odd).mpr da) cu.closed_coneFst.deg)).cast (by omega)).add
    ((raw.deg_comp cu'.closed_coneIn.deg (raw.deg_comp db cu.deg_coneS)).cast (by omega))

theorem cycle_coneMap (ca : (A.raw A').Cycle a) (cb : (B.raw B').Cycle b)
    (e : u'.comp a = b.comp u) :
    (cu.cone.raw cu'.cone).Cycle (cu.coneMap cu' a b) := by
  have h := congrArg (A.raw B').odd e
  simp [raw.odd_comp, cu'.deg.odd, cu.deg.odd] at h
  simp only [DG.Cycle, coneMap, map_add, raw.d_comp, d_coneT, ca.odd.eq,
    cu.closed_coneFst.cyc.eq, cu'.closed_coneIn.cyc.eq, cu'.closed_coneIn.deg.odd, tw_zero_apply,
    cb.eq, d_coneS, raw.zero_comp, raw.comp_zero, add_zero, zero_add, raw.comp_neg]
  rw [raw.comp_assoc, ← raw.comp_assoc u', h, raw.comp_assoc, add_neg_cancel]

theorem closed_coneMap (ca : a.Closed i) (cb : b.Closed i)
    (e : u'.comp a = b.comp u) : (cu.coneMap cu' a b).Closed i :=
  ⟨cu.deg_coneMap cu' ca.deg cb.deg, cu.cycle_coneMap cu' ca.cyc cb.cyc e⟩

theorem coneMap_coneIn (a : A.raw A') (b : B.raw B') :
    (cu.coneMap cu' a b).comp cu.coneIn = cu'.coneIn.comp b := by
  apply raw.ext'
  simp [coneMap_apply]

theorem coneFst_coneMap (a : A.raw A') (b : B.raw B') :
    cu'.coneFst.comp (cu.coneMap cu' a b) =
      ((A.raw A').odd a).comp cu.coneFst := by
  apply raw.ext'
  intro x c
  exact congrArg Prod.fst (cu.coneMap_apply cu' a b x c)

theorem coneS_coneMap (a : A.raw A') (b : B.raw B') :
    cu'.coneS.comp (cu.coneMap cu' a b) = b.comp cu.coneS := by
  apply raw.ext'
  intro x c
  exact congrArg Prod.snd (cu.coneMap_apply cu' a b x c)

end RawMap.Closed

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
