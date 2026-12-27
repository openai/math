module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BasicOpen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Vectors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.FramesProperties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S]

namespace LineMod.Trans

variable {i : R →+* S} {M : LineMod R} {N : LineMod S} (f : Trans i M N)

lemma injective_of_injective (hi : Function.Injective i) : Function.Injective f := by
  intro x y h
  refine M.ext_pair fun d => hi ?_
  rw [← f.pair_dual, ← f.pair_dual, h]

lemma map_eq_top_ff (hi : i.FaithfullyFlat) (I : Ideal R) : I.map i = ⊤ ↔ I = ⊤ := by
  have inj : Function.Injective (Ideal.map i) := by
    let := i.toAlgebra
    have : Module.FaithfullyFlat R S := hi
    exact Ideal.map_injective_of_faithfullyFlat (B := S)
  rw [← Ideal.map_top (f := i), inj.eq_iff]

lemma isFrame_ff (hi : i.FaithfullyFlat) (x : M) : N.IsFrame (f x) ↔ M.IsFrame x := by
  rw [isFrame_iff_coeff, isFrame_iff_coeff, coeff, map_eq_top_ff hi]

end LineMod.Trans

namespace LineMod

variable (M : LineMod R)

lemma eq_top_of_pair {D : Submodule R M}
    (h : ∀ I : Ideal R, (∀ x ∈ D, ∀ d, M.pair d x ∈ I) → I = ⊤) : D = ⊤ := by
  have : D.map M.doubleDual.toLinearMap = ⊤ :=
    (M⁻¹).eq_top_of_dual fun I k => h I fun x hx d => k _ ⟨x,hx,rfl⟩ d
  apply top_unique
  intro x _
  obtain ⟨y,hy,e⟩ := SetLike.ext_iff.mp this (M.doubleDual x) |>.mpr Submodule.mem_top
  exact (M.doubleDual.injective e) ▸ hy

lemma span_eq_top_iff_coeff {ι : Type*} (v : ι → M) :
    Submodule.span R (Set.range v) = ⊤ ↔ ⨆ j, M.coeff (v j) = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro r hr; clear hr
    induction r using M.pair_ind with
    | pair d x =>
      have : x ∈ Submodule.span R (Set.range v) := by rw [h]; trivial
      induction this using Submodule.span_induction with
      | mem _ h => obtain ⟨j,rfl⟩ := h; exact (le_iSup (fun j => M.coeff (v j)) j) (M.pair_mem_coeff ..)
      | zero => simp
      | add => rw [map_add]; exact Submodule.add_mem _ ‹_› ‹_›
      | smul => rw [map_smul]; exact Submodule.smul_mem _ _ ‹_›
    | zero => simp
    | add => exact Submodule.add_mem _ ‹_› ‹_›
  · intro h
    apply M.eq_top_of_pair
    intro I k
    apply top_unique
    rw [← h]
    refine iSup_le fun j => ?_
    rintro _ ⟨d,rfl⟩
    exact k _ (Submodule.subset_span ⟨j,rfl⟩) d

lemma Trans.span_ff {M : LineMod R} {N : LineMod S} {i : R →+* S}
    (f : Trans i M N) (hi : i.FaithfullyFlat) {ι : Type*} (v : ι → M) :
    Submodule.span S (Set.range fun j => f (v j)) = ⊤ ↔
      Submodule.span R (Set.range v) = ⊤ := by
  rw [span_eq_top_iff_coeff,span_eq_top_iff_coeff,← Trans.map_eq_top_ff hi,Ideal.map_iSup]
  simp only [Trans.coeff]

end LineMod

variable {X Y : Sch R} {p q r : X.Arg} {C D : Ctx X}

namespace LineBundle

variable (L : LineBundle X)

abbrev modAt (p : X.Arg) : LineMod p := L.fiber p.x

abbrev transport (i : p ⟶ q) : LineMod.Trans i.φ (L.modAt p) (L.modAt q) :=
  L.map i.φ i.base.w i.comm

@[simp] lemma transport_id (v : L.modAt p) : L.transport (𝟙 _) v = v := L.map_id _ _

@[simp] lemma transport_transport (i : p ⟶ q) (j : q ⟶ r) (v) :
    L.transport j (L.transport i v) = L.transport (i ≫ j) v :=
  L.map_map _ _ i.comm _ _ j.comm v

lemma injective_transport {i : p ⟶ q} (hi : i.FF) : Function.Injective (L.transport i) :=
  (L.transport i).injective_of_injective hi.injective

lemma framesFpqcEpi : Sch.FpqcEpi L.framesProj :=
  Sch.fpqcEpi_smooth _

@[instance_reducible] def frameCtx : Ctx X where
  obj p := (L.modAt p).Frame
  map i := (L.transport i).frame
  map_id s := LineMod.Frame.ext (L.transport_id s.val)
  map_map i j s := LineMod.Frame.ext (L.transport_transport i j s.val)
  cover p := by
    obtain ⟨_,_,i,h,⟨y,e⟩,hy⟩ := L.framesFpqcEpi p.x
    change y = _ at hy
    subst y
    exact ⟨_,p.to (.of i),h,⟨e⟩⟩

variable {L} {M : LineBundle X}

abbrev Section.atArg (s : L.Section) (p : X.Arg) : L.modAt p := s.app p.x

@[simp] lemma Section.transport (s : L.Section) (i : p ⟶ q) :
    L.transport i (s.atArg p) = s.atArg q := s.naturality _ _ _

abbrev Iso.atArg (f : L.Iso M) (p : X.Arg) : (L.modAt p).LEq (M.modAt p) := f.app p.x

lemma Iso.transport (f : L.Iso M) (i : p ⟶ q) (v) :
    M.transport i (f.atArg p v) = f.atArg q (L.transport i v) := f.naturality _ _ _ _

end LineBundle

namespace Ctx

variable {L M : LineBundle X} (C : Ctx X)

lemma section_ext {s t : L.Section}
    (h : ∀ (p : X.Arg) (_ : C p), s.atArg p = t.atArg p) : s = t := by
  apply LineBundle.Section.hom_injective
  exact C.hom_ext fun p t => congrArg (LineBundle.VecRaw.mk _) (h p t)

lemma section_desc (v : ∀ p : X.Arg, C p → L.modAt p)
    (hn : ∀ {p q : X.Arg} (i : p ⟶ q) (s : C p), L.transport i (v p s) = v q (C.map i s))
    (hi : ∀ p s t, v p s = v p t) :
    ∃ u : L.Section, ∀ p s, u.atArg p = v p s := by
  obtain ⟨f,h⟩ := C.desc (Y := L.vectors) (fun p s => ⟨p.x,v p s⟩)
    (fun {p q} i s => (L.mapVec_mk _ _ i.comm _).trans (congrArg _ (hn i s)))
    (fun p s t => congrArg _ (hi p s t))
  have e : f ≫ L.vectorProj = 𝟙 X := by
    refine C.hom_ext fun p s => ?_
    rw [Sch.comp_app, h p s]
    rfl
  obtain ⟨u,rfl⟩ := L.exists_vectorLift e
  exact ⟨u, fun p s => (LineBundle.VecRaw.mk.inj (h p s)).2.eq⟩

lemma isFrame (u : L.Section)
    (h : ∀ (p : X.Arg) (_ : C p), (L.modAt p).IsFrame (u.atArg p)) :
    u.IsFrame := by
  suffices ∀ p : X.Arg, (L.modAt p).IsFrame (u.atArg p) from
    u.isFrame_iff.mpr fun x => this (.of x)
  intro p
  obtain ⟨q,i,hi,⟨s⟩⟩ := C.cover p
  rw [← (L.transport i).isFrame_ff hi, u.transport]
  exact h q s

lemma iso_ext {u v : L.Iso M}
    (h : ∀ (p : X.Arg) (_ : C p), u.atArg p = v.atArg p) :
    u = v := by
  suffices ∀ p : X.Arg, u.atArg p = v.atArg p from
    LineBundle.Iso.ext fun x a => DFunLike.congr_fun (this (.of x)) a
  intro p
  obtain ⟨q,i,hi,⟨s⟩⟩ := C.cover p
  apply LinearEquiv.ext
  intro t
  apply M.injective_transport hi
  rw [u.transport,v.transport,h q s]

/-- A natural recipe for frames in this context. -/
structure Recipe (L : LineBundle X) where
  app {a : X.Arg} : C a → (L.modAt a).Frame
  naturality {a b : X.Arg} (i : a ⟶ b) (s : C a) :
    (L.transport i).frame (app s) = app (C.map i s)

namespace Recipe

variable {C}

@[ext] lemma ext {u v : C.Recipe L}
    (h : ∀ (p : X.Arg) (s : C p), u.app s = v.app s) : u = v := by
  cases u; cases v; congr; funext; apply h

def weight (u : C.Recipe L) : C.Code where
  app s t := (u.app s).ratio (u.app t)
  cocycle _ _ _ := (LineMod.Frame.eq_ratio_iff ..).mpr (by simp [mul_smul])
  naturality i s t := Eq.symm <| (LineMod.Frame.eq_ratio_iff ..).mpr (by
    rw [← u.naturality, ← u.naturality, ← LineMod.Trans.frame_smul, LineMod.Frame.ratio_smul])

@[simp] lemma weight_smul (u : C.Recipe L) (s t : C p) :
    u.weight.app s t • u.app t = u.app s := LineMod.Frame.ratio_smul ..

lemma weight_eq (u : C.Recipe L) (w : C.Code)
    (h : ∀ (p : X.Arg) (s t : C p), w.app s t • u.app t = u.app s) :
    u.weight = w :=
  Code.ext fun p s t => ((LineMod.Frame.eq_ratio_iff ..).mpr (h p s t)).symm

def taut (L : LineBundle X) : L.frameCtx.Recipe L :=
  ⟨id, fun _ _ => rfl⟩

def restrict (u : C.Recipe L) (v : D ⟶ C) : D.Recipe L where
  app s := u.app (v.app s)
  naturality i s := by rw [u.naturality,v.naturality]

@[simp] lemma weight_restrict (u : C.Recipe L) (v : D ⟶ C) :
    (u.restrict v).weight = Code.restrict v u.weight := rfl

def pull (u : C.Recipe L) (v : Y ⟶ X) : (C.pull v).Recipe (L.pull v) where
  app := u.app
  naturality i := u.naturality (i.push v)

@[simp] lemma weight_pull (u : C.Recipe L) (v : Y ⟶ X) :
    (u.pull v).weight = Code.pull v u.weight := rfl

def bc (u : C.Recipe L) (v : R →+* S) : (C.bc v).Recipe (L.bc v) where
  app := u.app
  naturality i := u.naturality i.unbc

@[simp] lemma weight_bc (u : C.Recipe L) (v : R →+* S) :
    (u.bc v).weight = Code.bc v u.weight := rfl

def map (u : C.Recipe L) (f : L.Iso M) : C.Recipe M where
  app s := (u.app s).map (f.atArg _)
  naturality i s := by
    rw [← u.naturality]
    exact LineMod.Frame.ext (f.transport _ _)

@[simp] lemma map_app (u : C.Recipe L) (f : L.Iso M) (s : C p) :
    (u.map f).app s = (u.app s).map (f.atArg p) := rfl

@[simp] lemma weight_map (u : C.Recipe L) (f : L.Iso M) : (u.map f).weight = u.weight :=
  weight_eq _ _ fun _ _ _ => by rw [map_app,← LineMod.Frame.smul_map,weight_smul,map_app]

def one (C : Ctx X) : C.Recipe 1 where
  app _ := LineMod.Frame.o
  naturality _ _ := LineMod.Trans.frame_one

@[simp] lemma weight_one : (one C).weight = 1 :=
  weight_eq _ _ fun _ _ _ => one_smul _ _

def mul (u : C.Recipe L) (v : C.Recipe M) : C.Recipe (L*M) where
  app s := (u.app s).mul (v.app s)
  naturality i s := by
    rw [← u.naturality, ← v.naturality]
    exact (L.transport i).frame_tensor (M.transport i) _ _

lemma mul_app (u : C.Recipe L) (v : C.Recipe M) (s : C p) :
    (u.mul v).app s = (u.app s).mul (v.app s) := rfl

@[simp] lemma weight_mul (u : C.Recipe L) (v : C.Recipe M) :
    (u.mul v).weight = u.weight * v.weight := by
  refine weight_eq _ _ fun _ _ _ => ?_
  rw [mul_app,mul_app,Code.mul_app,mul_smul,← LineMod.Frame.mul_smul,← LineMod.Frame.smul_mul]
  simp

def dual (u : C.Recipe L) : C.Recipe L⁻¹ where
  app s := (u.app s).dual
  naturality i s := by rw [← u.naturality]; exact (L.transport i).dual_frame _

lemma dual_app (u : C.Recipe L) (s : C p) : u.dual.app s = (u.app s).dual := rfl

@[simp] lemma weight_dual (u : C.Recipe L) : u.dual.weight = u.weight⁻¹ :=
  weight_eq _ _ fun _ _ _ => by
    rw [dual_app,dual_app,Code.inv_app,← LineMod.Frame.smul_dual,weight_smul]

def pow (u : C.Recipe L) (n : ℕ) : C.Recipe (L^n) where
  app s := (u.app s).pow n
  naturality i s := by rw [← u.naturality]; exact (L.transport i).frame_pow _ _

lemma pow_app (u : C.Recipe L) (n : ℕ) (s : C p) : (u.pow n).app s = (u.app s).pow n := rfl

@[simp] lemma weight_pow (u : C.Recipe L) (n : ℕ) : (u.pow n).weight = u.weight ^ n :=
  weight_eq _ _ fun _ _ _ => by
    rw [pow_app,pow_app,Code.pow_app,← LineMod.Frame.smul_pow,weight_smul]

lemma map_injective (u : C.Recipe L) : Function.Injective (u.map (M := M)) := by
  intro f g e
  refine C.iso_ext fun p s => LinearEquiv.ext fun x => ?_
  obtain ⟨r,rfl⟩ := (u.app s).spans x
  rw [map_smul,map_smul]
  exact congrArg _ (congrArg (fun v => (v.app s).val) e)

lemma desc_frame (u : C.Recipe L) (h : u.weight = 1) :
    ∃ v : L.Section, v.IsFrame ∧ ∀ (p : X.Arg) (s : C p), v.atArg p = (u.app s).val := by
  have eq {p} (s t : C p) : u.app s = u.app t := by simpa [h] using u.weight_smul t s
  obtain ⟨v,e⟩ := C.section_desc (fun _ s => (u.app s).val)
    (fun i s => congrArg LineMod.Frame.val (u.naturality i s))
    (fun _ s t => by rw [eq s t])
  exact ⟨v,C.isFrame v (fun p s => by rw [e p s]; exact (u.app s).spans),e⟩

lemma cl_zero (u : C.Recipe L) (h : u.weight = 1) : L.cl = 0 := by
  obtain ⟨_,e,_⟩ := u.desc_frame h
  exact e.trivialize.cl

lemma cl_eq (u : C.Recipe L) (v : C.Recipe M) (h : u.weight = v.weight) :
    L.cl = M.cl := sub_eq_zero.mp (by
      rw [sub_eq_add_neg]
      exact (u.mul v.dual).cl_zero (by simp [h]))

end Recipe
end Ctx

namespace Sch.Arg

abbrev eval (p : X.Arg) : X.Func →+* p := X.eval p.x

def evalUnit (p : X.Arg) : X.Funcˣ →* pˣ := Units.map p.eval.toMonoidHom

@[simp] lemma val_evalUnit (p : X.Arg) (u : X.Funcˣ) :
    (p.evalUnit u : p) = p.eval u := rfl

lemma eval_map (i : p ⟶ q) (a : X.Func) : q.eval a = i.φ (p.eval a) :=
  (congrArg (fun x => X.eval x a) i.comm.symm).trans (Sch.eval_map_apply _ _ _ _)

end Sch.Arg

namespace Ctx

variable (C : Ctx X)

lemma func_ext {a b : X.Func}
    (h : ∀ (p : X.Arg) (_ : C p), p.eval a = p.eval b) : a = b := by
  suffices ∀ p : X.Arg, p.eval a = p.eval b from Sch.func_ext fun x => this (.of x)
  intro p
  obtain ⟨q,i,hi,⟨s⟩⟩ := C.cover p
  apply hi.injective
  rw [← Sch.Arg.eval_map i, ← Sch.Arg.eval_map i, h q s]

lemma func_desc (f : ∀ p : X.Arg, C p → p)
    (hn : ∀ {p q : X.Arg} (i : p ⟶ q) (s : C p), i.φ (f p s) = f q (C.map i s))
    (hi : ∀ p s t, f p s = f p t) :
    ∃ a : X.Func, ∀ (p : X.Arg) (s : C p), p.eval a = f p s := by
  obtain ⟨v,h⟩ := C.section_desc (L := 1) f hn hi
  obtain ⟨a,e⟩ := X.exists_func v.app fun i w _ => (v.naturality i w rfl).symm
  exact ⟨a, fun p s => (e _).trans (h p s)⟩

lemma unit_desc (f : ∀ p : X.Arg, C p → pˣ)
    (hn : ∀ {p q : X.Arg} (i : p ⟶ q) (s : C p),
      Units.map i.φ.toMonoidHom (f p s) = f q (C.map i s))
    (hi : ∀ p s t, f p s = f p t) :
    ∃ a : X.Funcˣ, ∀ (p : X.Arg) (s : C p), p.evalUnit a = f p s := by
  obtain ⟨a,ha⟩ := C.func_desc (fun p s => f p s)
    (fun i s => congrArg Units.val (hn i s)) (fun _ _ _ => congrArg _ (hi _ _ _))
  obtain ⟨b,hb⟩ := C.func_desc (fun p s => (f p s)⁻¹.val)
    (fun i s => by rw [← hn,← map_inv]; rfl)
    (fun p s t => by rw [hi p s t])
  have e : a*b=1 := C.func_ext fun p s => by rw [map_mul,map_one,ha p s,hb p s]; simp
  exact ⟨⟨a,b,e,(mul_comm ..).trans e⟩, fun p s => Units.ext (ha p s)⟩

end Ctx

namespace LineBundle.Iso

variable (L : LineBundle X)

/-- Scaling isomorphism by a global unit. -/
def scale (u : X.Funcˣ) : L.Iso L where
  app x := LinearEquiv.smulOfUnit ((Sch.Arg.of x).evalUnit u)
  naturality := by
    intro _ _ _ _ _ _ x y i w e a
    change L.map i w e (X.eval x u • a) = X.eval y u • L.map i w e a
    subst y
    simp

lemma scale_at (u : X.Funcˣ) (a : L.modAt p) :
    (scale L u).atArg p a = p.eval u • a := rfl

lemma scale_frame (u : X.Funcˣ) (a : (L.modAt p).Frame) :
    a.map ((scale L u).atArg p) = p.evalUnit u • a := LineMod.Frame.ext rfl

variable {L} {M : LineBundle X}

lemma exists_normalized (h : L.cl = M.cl) (x : X.pt (.id R))
    (a : (L.fiber x).Frame) (b : (M.fiber x).Frame) :
    ∃ e : L.Iso M, a.map (e.app x) = b := by
  obtain ⟨e⟩ := cl_eq.mp h
  let r := b.ratio (a.map (e.app x))
  let u := Units.map (algebraMap R X.Func).toMonoidHom r
  refine ⟨e.trans (scale M u),?_⟩
  have hu : (Sch.Arg.of x).evalUnit u = r := Units.ext (Sch.eval_algebraMap _ _)
  exact (scale_frame (p := .of x) M u (a.map (e.app x))).trans (by
    rw [hu]; exact LineMod.Frame.ratio_smul ..)

end LineBundle.Iso

variable {L M : LineBundle X}

namespace Ctx.Recipe

lemma ratio_exists (u v : C.Recipe L) (h : u.weight = v.weight) :
    ∃ a : X.Funcˣ, ∀ (p : X.Arg) (s : C p), p.evalUnit a • v.app s = u.app s := by
  let f (p : X.Arg) (s : C p) := (u.app s).ratio (v.app s)
  refine (C.unit_desc f ?_ ?_).imp (fun a e p s => by rw [e p s]; exact LineMod.Frame.ratio_smul ..)
  · intro p q i s
    unfold f
    rw [LineMod.Frame.eq_ratio_iff,← v.naturality,← u.naturality,
      ← LineMod.Trans.frame_smul, LineMod.Frame.ratio_smul]
  · intro p s t
    unfold f
    apply (LineMod.Frame.eq_ratio_iff ..).mpr
    rw [← v.weight_smul t s, ← mul_smul, mul_comm, mul_smul,
      LineMod.Frame.ratio_smul, ← h, weight_smul]

lemma rigid (u v : C.Recipe L) (h : u.weight = v.weight)
    (p : X.Arg) (hp : Function.Injective p.eval) (s : C p)
    (hs : u.app s = v.app s) : u = v := by
  obtain ⟨a,e⟩ := u.ratio_exists v h
  have k : p.evalUnit a = 1 :=
    (v.app s).smul_injective ((e p s).trans (hs.trans (one_smul ..).symm))
  have ha : a = 1 := Units.ext (hp ((congrArg Units.val k).trans (map_one _).symm))
  subst a
  exact ext fun q t => by rw [← e,map_one,one_smul]

/-- Same weight implies a (unique) line bundle isomorphism carrying
one recipe to the other. -/
lemma exists_iso (u : C.Recipe L) (v : C.Recipe M) (h : u.weight = v.weight) :
    ∃ f : L.Iso M, u.map f = v := by
  obtain ⟨f⟩ := LineBundle.cl_eq.mp (u.cl_eq v h)
  obtain ⟨a,e⟩ := v.ratio_exists (u.map f) (by rw [weight_map,h])
  refine ⟨f.trans (.scale M a), ext fun p s => ?_⟩
  exact (LineBundle.Iso.scale_frame M a ((u.map f).app s)).trans (e p s)

end Ctx.Recipe

namespace LineBundle.Iso

lemma exists_scale (f g : L.Iso M) :
    ∃ a : X.Funcˣ, f.trans (scale M a) = g := by
  let u := Ctx.Recipe.taut L
  obtain ⟨a,e⟩ := (u.map g).ratio_exists (u.map f) (by simp)
  exact ⟨a,u.map_injective (Ctx.Recipe.ext fun p s =>
    (scale_frame M a ((u.map f).app s)).trans (e p s))⟩

lemma rigid (f g : L.Iso M) (p : X.Arg) (hp : Function.Injective p.eval)
    (s : (L.modAt p).Frame) (hs : s.map (f.atArg p) = s.map (g.atArg p)) : f = g :=
  (Ctx.Recipe.taut L).map_injective <|
    Ctx.Recipe.rigid _ _ (by simp) p hp s hs

end LineBundle.Iso
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
