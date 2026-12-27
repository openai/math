module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ConeExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

/-!
# The connecting morphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y : Land} {A B C T A' B' C' : Box X} {u : A.raw B} {v : B.raw C} {i : ℤ}

namespace RawMap.SES

variable (s : u.SES v)

theorem stalk (x : X.Pt) : DG.SES (s.left.hom x) (s.right.hom x) :=
  ⟨s.monic x, s.exact x, s.epic x⟩

/-- The canonical map from the cone. -/
def fromCone : s.left.cone.raw C :=
  raw.ofHom (fun x =>
    (s.left.hom x).coneDesc (s.right.hom x) (s.stalk x).zero)
    (fun _ _ _ h => v.gl h.2)

theorem fromCone_def : s.fromCone = v.comp s.left.coneS := rfl

@[simp] theorem fromCone_apply (x c) : s.fromCone x c = v x c.2 := rfl

theorem closed_fromCone : s.fromCone.Closed 0 := raw.closed_ofHom ..

theorem hom_fromCone (x : X.Pt) :
    s.closed_fromCone.hom x =
      (s.left.hom x).coneDesc (s.right.hom x) (s.stalk x).zero := by
  ext; rfl

theorem qi_fromCone : s.fromCone.QI 0 where
  toClosed := s.closed_fromCone
  bij x := by rw [s.hom_fromCone]; exact (s.stalk x).triangle.descQI

instance : IsIso (dcl s.fromCone) := s.qi_fromCone.iso

opaque δspec : { z : C ⟶ A // dcl s.fromCone ≫ z = -dcl s.left.coneFst } :=
  ⟨inv (dcl s.fromCone) ≫ _, IsIso.hom_inv_id_assoc ..⟩

/--
Connecting morphism, with sign convention "differential of a lift".
Equivalently, its composition with the map from the cone is
**minus** the connecting map in the cone diagram.
-/
def δ : C ⟶ A := s.δspec.1

@[reassoc] theorem fromCone_δ :
    dcl s.fromCone ≫ s.δ = -dcl s.left.coneFst :=
  s.δspec.2

theorem triangle : Triangle (dcl u) (dcl v) s.δ :=
  s.left.cone_triangle.neg_right.equiv _ _ _
    (by simp)
    (by rw [← s.closed_fromCone.dcl_comp s.left.closed_coneIn, Category.id_comp]; rfl)
    (by simp [s.fromCone_δ])
    (deg_id _) (deg_id _) s.closed_fromCone.deg_dcl

@[simp] theorem deg_δ : Deg 1 s.δ := s.triangle.dh

@[reassoc (attr := simp)] theorem comp_δ : dcl v ≫ s.δ = 0 := s.triangle.right.zero

@[reassoc (attr := simp)] theorem δ_comp : s.δ ≫ dcl u = 0 := s.triangle.left.zero

/-- Formula with a lift (not necessarily closed). -/
@[reassoc] theorem δ_lift {x : T.raw C} {z : T.raw A} (y : T.raw B)
    (e : v.comp y = x) (d : (T.raw B).d y = u.comp z) :
    dcl x ≫ s.δ = dcl z := by
  have cz : (T.raw A).Cycle z :=
    s.monic.cycle s.left (d ▸ DG.cycle_d _ y)
  let m := s.left.coneIn.comp y - s.left.coneT.comp z
  have cm : (T.raw s.left.cone).Cycle m := by
    simp [m, DG.Cycle, raw.d_comp, d, cz.eq,
      s.left.closed_coneIn.cyc.eq, s.left.closed_coneIn.deg.odd, s.left.d_coneT]
  have fst : s.left.coneFst.comp m = -z := by
    have h : s.left.coneFst.comp s.left.coneT = rid _ := rfl
    dsimp only [m]
    rw [raw.comp_sub, ← raw.comp_assoc, s.left.rawCone.zero,
      ← raw.comp_assoc _ _ z, h]
    simp
  have q : s.fromCone.comp m = x := by
    have h : s.left.coneS.comp s.left.coneT = 0 := rfl
    have h' : s.left.coneS.comp s.left.coneIn = rid _ := rfl
    rw [s.fromCone_def, raw.comp_assoc]
    dsimp only [m]
    rw [raw.comp_sub, ← raw.comp_assoc, h', ← raw.comp_assoc, h]
    simpa
  rw [← q, dcl_comp s.closed_fromCone.cyc cm, Category.assoc, s.fromCone_δ,
    Preadditive.comp_neg, ← dcl_comp s.left.closed_coneFst.cyc cm, fst]
  simp

/-- Dual formula using an extension. -/
@[reassoc] theorem δ_extend {x : C.raw T} {z : A.raw T} (y : B.raw T)
    (e : y.comp u = z) (d : (B.raw T).d y = x.comp v) :
    s.δ ≫ dcl z = odd (dcl x) := by
  have cx : (C.raw T).Cycle x :=
    s.epic.cycle s.right.cyc (d ▸ DG.cycle_d _ y)
  have cz : (A.raw T).Cycle z := by
    subst z
    simp [DG.Cycle, raw.d_comp, d, s.left.cyc.eq, s.zero]
  rw [← cancel_epi (dcl s.fromCone), s.fromCone_δ_assoc, Preadditive.neg_comp,
      ← dcl_comp cz s.left.closed_coneFst.cyc, odd_dcl,
      ← dcl_comp cx.odd s.closed_fromCone.cyc, ← dcl_neg]
  apply dcl_congr
  refine ⟨((B.raw T).odd y).comp s.left.coneS, ?_⟩
  rw [raw.d_comp, DG.d_odd, d, raw.odd_comp, s.right.deg.odd, tw_zero_apply,
    raw.neg_comp, raw.comp_assoc, ← s.fromCone_def, DG.odd_odd,
    s.left.d_coneS, raw.comp_neg, ← raw.comp_assoc, e]
  abel

variable {u' : A'.raw B'} {v' : B'.raw C'}
  {a : A.raw A'} {b : B.raw B'} {c : C.raw C'}

/-- Naturality with mixed degrees. -/
@[reassoc] theorem δ_nat (s' : u'.SES v')
    (ca : (A.raw A').Cycle a) (cb : (B.raw B').Cycle b) (cc : (C.raw C').Cycle c)
    (e : b.comp u = u'.comp a) (q : c.comp v = v'.comp b) :
    s.δ ≫ odd (dcl a) = dcl c ≫ s'.δ := by
  have m := s.left.cycle_coneMap s'.left ca cb e.symm
  have h : c.comp s.fromCone = s'.fromCone.comp (s.left.coneMap s'.left a b) := by
    rw [s.fromCone_def, ← raw.comp_assoc, q, s'.fromCone_def, raw.comp_assoc, raw.comp_assoc,
      s.left.coneS_coneMap]
  rw [← cancel_epi (dcl s.fromCone), s.fromCone_δ_assoc, Preadditive.neg_comp,
    odd_dcl, ← dcl_comp ca.odd s.left.closed_coneFst.cyc,
    ← dcl_comp_assoc cc s.closed_fromCone.cyc, h,
    dcl_comp_assoc s'.closed_fromCone.cyc m, s'.fromCone_δ,
    Preadditive.comp_neg, ← dcl_comp s'.left.closed_coneFst.cyc m,
    s.left.coneFst_coneMap]

@[reassoc] theorem δ_nat_tw (s' : u'.SES v')
    (ca : a.Closed i) (cb : b.Closed i) (cc : c.Closed i)
    (e : b.comp u = u'.comp a) (q : c.comp v = v'.comp b) :
    s.δ ≫ dcl a = tw i (dcl c ≫ s'.δ) := by
  rw [← s.δ_nat s' ca.cyc cb.cyc cc.cyc e q, ca.deg_dcl.odd, comp_tw, tw_tw]

@[reassoc] theorem δ_nat₀ (s' : u'.SES v')
    (ca : a.Closed 0) (cb : b.Closed 0) (cc : c.Closed 0)
    (e : b.comp u = u'.comp a) (q : c.comp v = v'.comp b) :
    s.δ ≫ dcl a = dcl c ≫ s'.δ :=
  s.δ_nat_tw s' ca cb cc e q

/--
Preservation by the derived action of a DG functor when the raw
sequence is sent to a raw SES. Only the left term need be clean.
-/
theorem act_δ {obj : Box X → Box Y} (F : RawOp obj) (pA : F.Clean A)
    (t : (F.map u).SES (F.map v)) : F.act s.δ = t.δ := by
  obtain ⟨y,e⟩ := A.inj_resolve.extend s.left.deg s.monic A.embed
  have z : ((B.raw A.resolve).d y).comp u = 0 := by
    have h := congrArg (A.raw A.resolve).d e
    simpa [raw.d_comp, s.left.cyc.eq, A.closed_embed.cyc.eq] using h
  obtain ⟨x,d⟩ := s.exists_desc z
  have cx : (C.raw A.resolve).Cycle x :=
    s.epic.cycle s.right.cyc (by rw [d]; exact DG.cycle_d ..)
  have p := F.clean_of_inj A.inj_resolve
  have := F.isIso_act pA p (dcl A.embed)
  rw [← cancel_mono (F.act (dcl A.embed)), ← F.act_comp pA p,
    s.δ_extend y e d.symm, ← F.odd_act, F.act_dcl p cx, F.act_dcl p A.closed_embed.cyc]
  symm
  exact t.δ_extend (F.map y) (by rw [← F.map_comp, e])
    (by rw [DG.Hom.d_apply₀, ← F.map_comp, d])

theorem pb_δ (f : Y ⟶ X) : pb f s.δ = (s.rp f).δ :=
  s.act_δ (pullOp f) (clean_pull ..) (s.rp f)

end RawMap.SES

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
