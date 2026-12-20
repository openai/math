module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.TB

/-!
# Locality for twists
Detection and gluing on étale covers (in particular, opens).
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

open Limits Matrix Function
variable {X Y Z : Scheme.{0}} {i j : Type} {ι : Type*}

def EtLocally (X : Scheme.{0}) (P : ∀ {U : Scheme.{0}}, (U ⟶ X) → Prop) :=
  ∀ x, ∃ (U : Scheme.{0}) (f : U ⟶ X), Etale f ∧ x ∈ Set.range f ∧ P f

variable {P Q : ∀ {U}, (U ⟶ X) → Prop}

lemma EtLocally.imp (h : EtLocally X P) (k : ∀ {U} (f : U ⟶ X), Etale f → P f → Q f) :
    EtLocally X Q :=
  fun x ↦
    let ⟨_,f,hf,hx,h⟩ := h x
    ⟨_,f,hf,hx,k f hf h⟩

lemma EtLocally.opens
    (h : ∀ x, ∃ U : X.Opens, x ∈ U ∧ P U.ι) : EtLocally X P :=
  fun x ↦
    let ⟨U,hx,h⟩ := h x
    ⟨_,U.ι,inferInstance,by rwa [U.range_ι],h⟩

lemma EtLocally.cover {U : ι → Scheme.{0}} (f : ∀ a, U a ⟶ X) [∀ a, Etale (f a)]
    (cover : ∀ x, ∃ a, x ∈ Set.range (f a)) (h : ∀ a, P (f a)) : EtLocally X P :=
  fun x ↦
    let ⟨a,hx⟩ := cover x
    ⟨_,f a,inferInstance,hx,h a⟩

namespace R0

lemma etLocally_eq {a b : X.R0}
    (h : EtLocally X (fun f ↦ f.r0 a = f.r0 b)) : a = b := ext_etale h

lemma mat_ext {F G : Matrix j i X.R0}
    (h : ∀ p : X.GeomPt, F.map p.r0 = G.map p.r0) : F = G :=
  Matrix.ext fun x y ↦ ext fun p ↦ congrFun (congrFun (h p) x) y

lemma mat_ext_etale {F G : Matrix j i X.R0}
    (h : EtLocally X (fun f ↦ F.map f.r0 = G.map f.r0)) : F = G := by
  refine Matrix.ext fun x y ↦ etLocally_eq (h.imp ?_)
  exact fun f _ d ↦ congrFun (congrFun d x) y

lemma vec_ext {s t : i → X.R0}
    (h : ∀ p : X.GeomPt, p.r0 ∘ s = p.r0 ∘ t) : s = t :=
  funext fun x ↦ ext fun p ↦ congrFun (h p) x

lemma vec_ext_etale {s t : i → X.R0}
    (h : EtLocally X (fun f ↦ f.r0 ∘ s = f.r0 ∘ t)) : s = t :=
  funext fun x ↦ etLocally_eq (h.imp (fun _ _ d ↦ congrFun d x))

end R0

namespace R1

lemma etLocally_eq {a b : X.R1}
    (h : EtLocally X (fun f ↦ f.r1 a = f.r1 b)) : a = b := ext_etale h

lemma mat_ext {F G : Matrix j i X.R1}
    (h : ∀ p : X.GeomPt, F.map p.r1 = G.map p.r1) : F = G :=
  Matrix.ext fun x y ↦ ext fun p ↦ congrFun (congrFun (h p) x) y

lemma mat_ext_etale {F G : Matrix j i X.R1}
    (h : EtLocally X (fun f ↦ F.map f.r1 = G.map f.r1)) : F = G := by
  refine Matrix.ext fun x y ↦ etLocally_eq (h.imp ?_)
  exact fun f _ d ↦ congrFun (congrFun d x) y

lemma vec_ext {s t : i → X.R1}
    (h : ∀ p : X.GeomPt, p.r1 ∘ s = p.r1 ∘ t) : s = t :=
  funext fun x ↦ ext fun p ↦ congrFun (h p) x

lemma vec_ext_etale {s t : i → X.R1}
    (h : EtLocally X (fun f ↦ f.r1 ∘ s = f.r1 ∘ t)) : s = t :=
  funext fun x ↦ etLocally_eq (h.imp (fun _ _ d ↦ congrFun d x))

end R1

namespace R2

lemma etLocally_eq {a b : X.R2}
    (h : EtLocally X (fun f ↦ f.r2 a = f.r2 b)) : a = b := ext_etale h

lemma mat_ext {F G : Matrix j i X.R2}
    (h : ∀ p : X.GeomPt, F.map p.r2 = G.map p.r2) : F = G :=
  Matrix.ext fun x y ↦ ext fun p ↦ congrFun (congrFun (h p) x) y

lemma mat_ext_etale {F G : Matrix j i X.R2}
    (h : EtLocally X (fun f ↦ F.map f.r2 = G.map f.r2)) : F = G := by
  refine Matrix.ext fun x y ↦ etLocally_eq (h.imp ?_)
  exact fun f _ d ↦ congrFun (congrFun d x) y

lemma vec_ext {s t : i → X.R2}
    (h : ∀ p : X.GeomPt, p.r2 ∘ s = p.r2 ∘ t) : s = t :=
  funext fun x ↦ ext fun p ↦ congrFun (h p) x

lemma vec_ext_etale {s t : i → X.R2}
    (h : EtLocally X (fun f ↦ f.r2 ∘ s = f.r2 ∘ t)) : s = t :=
  funext fun x ↦ etLocally_eq (h.imp (fun _ _ d ↦ congrFun d x))

end R2

namespace R0

def vec (s : ∀ p : X.GeomPt, i → p.O) : i → X.R0 :=
  fun x ↦ mk (fun p ↦ s p x)

def mat (F : ∀ p : X.GeomPt, Matrix j i p.O) : Matrix j i X.R0 :=
  .of fun x y ↦ mk (fun p ↦ F p x y)

@[simp] lemma eval_vec (s : ∀ p : X.GeomPt, i → p.O) (p : X.GeomPt) : p.r0 ∘ vec s = s p :=
  funext fun _ ↦ r0_mk ..

@[simp] lemma eval_mat (F : ∀ p : X.GeomPt, Matrix j i p.O) (p : X.GeomPt) :
    (mat F).map p.r0 = F p :=
  Matrix.ext fun _ _ ↦ r0_mk ..

lemma isEquiv_iff [Fintype i] [Fintype j] {F : Matrix j i X.R0} :
    F.IsEquiv ↔ ∀ p : X.GeomPt, (F.map p.r0).IsEquiv := by
  refine ⟨fun h p ↦ h.map _, fun h ↦ ?_⟩
  classical
  choose G a b using fun p ↦ (h p).exists_inv
  exact .of_inverse (mat G)
    (mat_ext fun p ↦ by rw [Matrix.map_mul,rmap_one,eval_mat,a])
    (mat_ext fun p ↦ by rw [Matrix.map_mul,rmap_one,eval_mat,b])

end R0

lemma _root_.Matrix.isEquiv_map_bijective_iff [Fintype i] [Fintype j]
    {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S} (hf : Bijective f)
    (F : Matrix j i R) : (F.map f).IsEquiv ↔ F.IsEquiv := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
  let e := RingEquiv.ofBijective f hf
  rw [show F = (F.map f).map e.symm.toRingHom from
    Matrix.ext fun _ _ ↦ (e.symm_apply_apply _).symm]
  exact h.map _

lemma R0.isEquiv_etale [Fintype i] [Fintype j] {F : Matrix j i X.R0}
    (h : EtLocally X (fun f ↦ (F.map f.r0).IsEquiv)) : F.IsEquiv := by
  apply isEquiv_iff.mpr
  intro p
  obtain ⟨_,f,_,hp,h⟩ := h p.center
  obtain ⟨q,rfl⟩ := geomPt_push_exists f _ hp
  rw [← isEquiv_map_bijective_iff (q.bijective_mapO f), ← rmap_sq (eval_r0 q f)]
  exact h.map _

lemma R1.isEquiv_etale [Fintype i] {F : Matrix i i X.R1}
    (h : EtLocally X (fun f ↦ (F.map f.r1).IsEquiv)) : F.IsEquiv := by
  classical
  rw [isEquiv_square,isUnit_iff_isUnit_det]
  apply isUnit_etale
  exact h.imp (Q := fun f ↦ IsUnit (f.r1 F.det)) (fun f _ e ↦ by rw [← rmap_det]; exact e.det)

section
variable {U : ι → Scheme.{0}} (f : ∀ a, U a ⟶ X) [∀ a, Etale (f a)]
  (cover : ∀ x, ∃ a, x ∈ Set.range (f a))
include cover

lemma R0.glue_vec (s : ∀ a, i → (U a).R0)
    (compat : ∀ a b, (pullback.fst (f a) (f b)).r0 ∘ s a =
      (pullback.snd (f a) (f b)).r0 ∘ s b) :
    ∃ t, ∀ a, (f a).r0 ∘ t = s a := by
  choose t ht using fun x ↦
    R0.glue f cover (fun a ↦ s a x) (fun a b ↦ congrFun (compat a b) x)
  exact ⟨t,fun a ↦ funext fun x ↦ ht x a⟩

lemma R0.glue_mat (F : ∀ a, Matrix j i (U a).R0)
    (compat : ∀ a b, (F a).map (pullback.fst (f a) (f b)).r0 =
      (F b).map (pullback.snd (f a) (f b)).r0) :
    ∃ G : Matrix j i X.R0, ∀ a, G.map (f a).r0 = F a := by
  choose G hG using fun x y ↦
    R0.glue f cover (fun a ↦ F a x y) (fun a b ↦ congrFun (congrFun (compat a b) x) y)
  exact ⟨.of G,fun a ↦ Matrix.ext fun x y ↦ hG x y a⟩

lemma R1.glue_mat (F : ∀ a, Matrix j i (U a).R1)
    (compat : ∀ a b, (F a).map (pullback.fst (f a) (f b)).r1 =
      (F b).map (pullback.snd (f a) (f b)).r1) :
    ∃ G : Matrix j i X.R1, ∀ a, G.map (f a).r1 = F a := by
  choose G hG using fun x y ↦
    R1.glue f cover (fun a ↦ F a x y) (fun a b ↦ congrFun (congrFun (compat a b) x) y)
  exact ⟨.of G,fun a ↦ Matrix.ext fun x y ↦ hG x y a⟩

lemma TL.glue (L : ∀ a, (U a).TL)
    (compat : ∀ a b, (pullback.fst (f a) (f b)).tlMap (L a) =
      (pullback.snd (f a) (f b)).tlMap (L b)) :
    ∃ M, ∀ a, (f a).tlMap M = L a := by
  obtain ⟨x,hx⟩ := R1.glue f cover (fun a ↦ (L a).mat)
    (fun a b ↦ congrArg TL.mat (compat a b))
  have h : IsUnit x := by
    apply R1.isUnit_etale
    change EtLocally X (fun g ↦ IsUnit (g.r1 x))
    exact .cover f cover (fun a ↦ by rw [hx]; exact (L a).isUnit)
  exact ⟨.ofUnit h.unit,fun a ↦ TL.ext (hx a)⟩

lemma TB.glue [Fintype i] [DecidableEq i] (A : ∀ a, (U a).TB i)
    (compat : ∀ a b, (A a).pull (pullback.fst (f a) (f b)) =
      (A b).pull (pullback.snd (f a) (f b))) :
    ∃ B : X.TB i, ∀ a, B.pull (f a) = A a := by
  obtain ⟨F,hF⟩ := R1.glue_mat f cover (fun a ↦ (A a).mat)
    (fun a b ↦ congrArg TB.mat (compat a b))
  have h : F.IsEquiv := R1.isEquiv_etale (.cover f cover fun a ↦ by rw [hF]; exact (A a).equiv)
  exact ⟨⟨F,h⟩,fun a ↦ TB.ext (hF a)⟩

end

lemma isGerb_etale {g : X.R2ˣ}
    (h : EtLocally X (fun f ↦ IsGerb (Units.map f.r2.toMonoidHom g))) :
    IsGerb g := by
  intro Y i y
  obtain ⟨U,f,_,hx,h⟩ := h (i y)
  have e : y ∈ Set.range (pullback.fst i f) := by rwa [Pullback.range_fst,Set.mem_preimage]
  obtain ⟨p,rfl⟩ := e
  obtain ⟨V,j,_,⟨q,rfl⟩,L,hL⟩ := h (pullback.snd i f) p
  refine ⟨_,j ≫ pullback.fst i f,inferInstance,⟨q,rfl⟩,L,?_⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,Hom.r2_comp]
  exact hL

lemma isGerb_of_local {g : X.R2ˣ}
    (h : EtLocally X (fun {U} f ↦ ∃ L, U.curb L = Units.map f.r2.toMonoidHom g)) :
    IsGerb g :=
  isGerb_etale (h.imp fun f _ e ↦ by obtain ⟨L,e⟩ := e; rw [← e]; exact isGerb_curb L)

lemma Gerb.ext_etale {g k : X.Gerb}
    (h : EtLocally X (fun f ↦ f.gerbMap g = f.gerbMap k)) : g = k :=
  Gerb.ext (R2.etLocally_eq (h.imp fun _ _ e ↦ congrArg Gerb.mat e))

lemma TL.ext_etale {L M : X.TL}
    (h : EtLocally X (fun f ↦ f.tlMap L = f.tlMap M)) : L = M :=
  TL.ext (R1.etLocally_eq (h.imp fun _ _ e ↦ congrArg TL.mat e))

lemma TL.reg_etale {L : X.TL} {u}
    (h : EtLocally X (fun f ↦ (f.tlMap L).Reg (f.r0 u))) : L.Reg u :=
  R1.etLocally_eq (h.imp fun f _ e ↦ by rw [map_mul,f.r1_v1,f.r1_v0]; exact e)

namespace TB

variable [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
variable {A : X.TB i} {B : X.TB j}

lemma ext_etale {A' : X.TB i} (h : EtLocally X (fun f ↦ A.pull f = A'.pull f)) :
    A = A' :=
  ext (R1.mat_ext_etale (h.imp fun _ _ e ↦ congrArg mat e))

lemma charge_etale {g}
    (h : EtLocally X (fun f ↦ (A.pull f).Charge (f.gerbMap g))) :
    A.Charge g :=
  R2.mat_ext_etale (h.imp fun f _ e ↦ by
    rw [rmap_smul,Matrix.map_mul,rmap_sq f.r2_e02,rmap_sq f.r2_e12,rmap_sq f.r2_e01]
    exact e)

lemma neutral_etale (h : EtLocally X (fun f ↦ (A.pull f).Neutral)) : A.Neutral :=
  charge_etale (h.imp fun f _ e ↦ by rw [map_one]; exact e)

lemma reg_etale {s}
    (h : EtLocally X (fun f ↦ (A.pull f).Reg (f.r0 ∘ s))) : A.Reg s :=
  R1.vec_ext_etale (h.imp fun f _ e ↦ by rw [rmap_mulVec,vmap_sq f.r1_v1,vmap_sq f.r1_v0]; exact e)

lemma hom_etale {F : Matrix j i X.R0}
    (h : EtLocally X (fun f ↦ (A.pull f).Hom (B.pull f) (F.map f.r0))) :
    A.Hom B F :=
  R1.mat_ext_etale (h.imp fun f _ e ↦ by
    rw [Matrix.map_mul,Matrix.map_mul,rmap_sq f.r1_v1,rmap_sq f.r1_v0]; exact e)

lemma iso_etale {F : Matrix j i X.R0}
    (h : EtLocally X (fun f ↦ (A.pull f).Iso (B.pull f) (F.map f.r0))) :
    A.Iso B F :=
  ⟨hom_etale (h.imp fun _ _ e ↦ e.hom),
   R0.isEquiv_etale (h.imp fun _ _ e ↦ e.equiv)⟩

lemma frame_etale {F : Matrix i i X.R0}
    (h : EtLocally X (fun f ↦ (A.pull f).Frame (F.map f.r0))) :
    A.Frame F :=
  iso_etale (h.imp fun _ _ e ↦ by rw [pull_one]; exact e)

end TB
end AlgebraicGeometry.Scheme
