module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Scalar.Kummer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CodeEffective

/-!
# From power square to radical of line bundle

Suppose `f : Y → L.frames` is smooth surjective and carries a lifted
action μ covering the action on frames via nth power. More precisely
the action should give a power square: over Gm × Y mapped to frames by
`(z,y) ↦ z f(y)`, pullback of f identifies via μ with nth power
`(z,y) ↦ (z^n,y)`. Then Y behaves like a frame bundle with
transition cocycle whose nth power presents L. We descend it to a line,
realizing the putative root.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
open BSD.Common Sch LineBundle

set_option backward.isDefEq.respectTransparency false

namespace BSD.Weight.Scalar

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {a : R →+* S} {b : R →+* T} {n : ℕ}
variable {X Y : Sch R} {L : LineBundle X}

@[expose] public section

abbrev Tor (R : Type) [CommRing R] := (GS.Gm R).space

def tw (z : Sˣ) (e : L.Total a) : L.Total a := z • e

def turnMap (f : Y ⟶ L.frames) : (Tor R).prod Y ⟶ L.frames where
  app a p := tw (Additive.toMul p.1) (f.app a p.2)
  naturality := by
    rintro S T _ _ a b i h ⟨z,y⟩
    change tw (Units.map i.toMonoidHom _) (f.app b (Y.map i h y)) =
      L.mapTotal i h (tw _ _)
    unfold tw
    rw [mapTotal_smul,f.naturality]
    rfl

def Radical.frames (N : Radical n L) : N.line.frames ⟶ L.frames :=
  ⟨fun _ p => ⟨p.point,N.on _ p.frame⟩, fun i h _ => congrArg _ (N.on_map i h rfl _)⟩

lemma Radical.Iso.frame_eq {N M : Radical n L} (e : N.Iso M) :
    ∃ g, g ≫ M.frames = N.frames := by
  let g : N.line.frames ⟶ M.line.frames := {
    app _ p := ⟨p.point,p.frame.map (e.iso.app _)⟩
    naturality i h _ := congrArg _ (LineMod.Frame.ext (e.iso.naturality i h rfl _).symm)
  }
  exact ⟨g, hom_ext fun _ _ => congrArg _ (e.comm ..)⟩

def turnPower (n : ℕ) (Y : Sch R) : (Tor R).prod Y ⟶ (Tor R).prod Y :=
  prodLift (prodFst _ _ ≫ gpow R n) (prodSnd _ _)

structure PowerSquare (n : ℕ) (f : Y ⟶ L.frames) where
  μ : (Tor R).prod Y ⟶ Y
  pb : PtPullback μ (turnPower n Y) f (turnMap f)
  mul {S : Type} [CommRing S] {a : R →+* S} (z w : Sˣ) (y : Y.pt a) :
    μ.app a (.ofMul (z * w),y) = μ.app a (.ofMul z, μ.app a (.ofMul w,y))

end

namespace PowerSquare

variable {f : Y ⟶ L.frames} (P : PowerSquare n f)

def act (z : Sˣ) (y : Y.pt a) : Y.pt a := P.μ.app a (.ofMul z,y)

lemma equivariant (z : Sˣ) (y : Y.pt a) :
    f.app a (P.act z y) = tw (z^n) (f.app a y) :=
  congr(($(P.pb.w)).app a (.ofMul z, y))

lemma act_mul (z w : Sˣ) (y : Y.pt a) :
    P.act (z*w) y = P.act z (P.act w y) := P.mul ..

lemma act_map (i : S →+* T) (h : i.comp a = b) (z : Sˣ) (y : Y.pt a) :
    P.act (Units.map i.toMonoidHom z) (Y.map i h y) = Y.map i h (P.act z y) :=
  P.μ.naturality i h (.ofMul z,y)

lemma pick (u : L.Total a) (x : X.pt a) (h : u.point = x) :
    ∃ v, u = TotalRaw.mk x v := by subst x; exact ⟨_,rfl⟩

variable [Surjective f.scheme.left] [Smooth f.scheme.left] {p q : X.Arg}

abbrev C := Ctx.lifts (f ≫ L.framesProj) (FpqcEpi.comp (fpqcEpi_smooth f) L.framesFpqcEpi)

def e (s : C (f := f) p) : (L.modAt p).Frame := (pick _ _ s.property).choose

lemma fe (s : C (f := f) p) : f.app _ s.val = ⟨p.x,e s⟩ :=
  (pick _ _ s.property).choose_spec

def origin : (C (f := f)).Recipe L where
  app := e
  naturality := by
    intro p q i s
    have k := fe ((C (f := f)).map i s)
    change f.app _ (Y.map i.φ i.base.w s.val) = _ at k
    rw [f.naturality,fe] at k
    have v : (Total.mapTo (L := L) ⟨p.x,e s⟩ i.φ _ i.comm) = _ :=
      (Total.mapTo_eq ..).trans k
    exact (TotalRaw.mk.inj v).2.eq

local notation "D" => C (f := f)

lemma pow_eq (s t : D p) (z : pˣ) (h : P.act z t.val = s.val) :
    z^n = (e s).ratio (e t) := by
  have k := P.equivariant z t.val
  rw [h,fe,fe] at k
  exact (LineMod.Frame.eq_ratio_iff ..).mpr (TotalRaw.mk.inj k.symm).2.eq

lemma simply (s t : D p) : ∃! z, P.act z t.val = s.val := by
  let r := (e s).ratio (e t)
  have h : f.app _ s.val = tw r (f.app _ t.val) := by
    rw [fe,fe]
    exact congrArg _ ((e s).ratio_smul (e t)).symm
  obtain ⟨⟨z,y⟩,ha,hb⟩ := P.pb.lift s.val (.ofMul r,t.val) h
  have ey : y = t.val := congrArg Prod.snd hb
  subst y
  refine ⟨Additive.toMul z,ha, fun w hw => ?_⟩
  have w2 : (turnPower n Y).app _ (.ofMul w,t.val) = (.ofMul r,t.val) :=
    Prod.ext (congrArg Additive.ofMul (P.pow_eq s t w hw)) rfl
  have eq := P.pb.ext (by exact hw.trans ha.symm) (w2.trans hb.symm)
  exact congrArg Additive.toMul (congrArg Prod.fst eq)

def ratio (s t : D p) := (P.simply s t).exists.choose

lemma ratio_act (s t : D p) : P.act (P.ratio s t) t.val = s.val :=
  (P.simply s t).exists.choose_spec

lemma unique (s t : D p) {z} (h : P.act z t.val = s.val) : z = P.ratio s t :=
  (P.simply s t).unique h (P.ratio_act s t)

def code : (D).Code where
  app := P.ratio
  cocycle s t u := P.unique s u (by rw [act_mul,ratio_act,ratio_act])
  naturality := by
    intro p q i s t
    symm
    apply P.unique
    exact (P.act_map _ _ _ _).trans (by rw [ratio_act]; rfl)

lemma toRoot : ∃ (N : Radical n L) (v : (D).Recipe N.line), v.weight = P.code ∧
    ∀ p (s : D p), N.on _ (v.app s) = e s := by
  obtain ⟨M,v,h⟩ := P.code.effective
  obtain ⟨g,k⟩ := (v.pow n).exists_iso (origin (f := f)) (by
    rw [Ctx.Recipe.weight_pow,h]
    apply Ctx.Code.ext
    intro p s t
    rw [Ctx.Code.pow_app]
    exact P.pow_eq s t _ (P.ratio_act s t))
  exact ⟨⟨M,g⟩,v,h, fun p s => congr($(k).app s)⟩

end PowerSquare

private lemma taut_map {p q : L.frames.Arg} (i : p ⟶ q) :
    (L.transport (i.push L.framesProj)).frame p.x.frame = q.x.frame := by
  have k := Total.mapTo_eq (L := L) p.x _ _ (i.push L.framesProj).comm
  exact (TotalRaw.mk.inj (show _ = TotalRaw.mk q.x.point q.x.frame from k.trans i.comm)).2.eq

namespace PowerSquare

variable {f : Y ⟶ L.frames} [Surjective f.scheme.left] [Smooth f.scheme.left]

public lemma radical (P : PowerSquare n f) :
    ∃ (N : Radical n L), ∃ g, g ≫ f = N.frames := by
  obtain ⟨N,v,h,k⟩ := P.toRoot
  let E := (C (f := f)).pull N.line.framesProj
  let r (p : N.line.frames.Arg) (s : E p) := p.x.frame.ratio (v.app s)
  have spec (p : N.line.frames.Arg) (s : E p) : r p s • v.app s = p.x.frame :=
    LineMod.Frame.ratio_smul ..
  refine (E.desc (fun p s => P.act (r p s) s.val) ?_ ?_).elim ?_
  · intro p q i s
    have rm : Units.map i.φ.toMonoidHom (r p s) = r q (E.map i s) := by
      apply (LineMod.Frame.eq_ratio_iff ..).mpr
      let j := i.push N.line.framesProj
      have e := (N.line.transport j).frame_smul (r p s) (v.app s)
      rw [spec,v.naturality] at e
      exact e.symm.trans (taut_map i)
    rw [← rm]
    exact (P.act_map _ _ _ _).symm
  · intro p s t
    have eq : r p s * P.code.app s t = r p t := by
      apply (LineMod.Frame.eq_ratio_iff ..).mpr
      rw [mul_smul, ← h, Ctx.Recipe.weight_smul, spec]
    rw [← eq, act_mul]
    exact congrArg _ (P.ratio_act s t).symm
  · intro g hg
    refine ⟨N,g,E.hom_ext fun p s => ?_⟩
    rw [Sch.comp_app,hg p s,P.equivariant,fe s,← k]
    exact congrArg _ ((N.on_smul _ _ _).symm.trans (congrArg _ (spec ..)))

end PowerSquare

end BSD.Weight.Scalar

end OAI.NumberTheory.BirchSwinnertonDyer
