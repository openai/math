module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.PassRings
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.RawRoots

/-!
# Root lifting in low cochains

Suppose `f : X ⟶ Y` is integral radicial (e.g. closed immersion),
`n` invertible. Then the pullback on degree i raw cochains induces
a surjection on μ_n, i=0,1,2. For surjective `f` (universal homeomorphism)
this is an isomorphism, yielding e.g. `f.lift_curv`: unique lifting of
a trivialization given a lift of its nth power.
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence OAI.AlgebraicGeometry.FunctionFieldBSD

namespace AlgebraicGeometry.Scheme.Hom

open EtSite (Pass)

variable [EtIntegralBC.{1}] {X Y : Scheme.{0}} (f : X ⟶ Y)
  [IsIntegralHom f] [UniversallyInjective f] {n : ℕ}

lemma lift_mu (hn : IsUnit (n : Γ(Y, ⊤))) : (Pass.lift n).Rings f := by
  refine Pass.rings _ f trivial fun x => Pass.lift_units.mpr fun b e => ?_
  obtain ⟨a, ha⟩ := (Mu.muMap_bijective hn f x).surjective
    ⟨Additive.ofMul b, congrArg Additive.ofMul e⟩
  exact ⟨Additive.toMul a.val, congrArg Additive.toMul a.2,
    congrArg (fun c => Additive.toMul c.val) ha⟩

lemma r0_lift_root (hn : IsUnit (n : Γ(Y, ⊤))) {a : Y.R0ˣ} {b : X.R0ˣ}
    (e : b ^ n = Units.map f.r0.toMonoidHom a) :
    ∃ z : Y.R0ˣ, z ^ n = a ∧ Units.map f.r0.toMonoidHom z = b :=
  (f.lift_mu hn).r0.lift_root (GerbBridge.root0 hn) e

lemma r1_lift_root (hn : IsUnit (n : Γ(Y, ⊤))) {a : Y.R1ˣ} {b : X.R1ˣ}
    (e : b ^ n = Units.map f.r1.toMonoidHom a) :
    ∃ z : Y.R1ˣ, z ^ n = a ∧ Units.map f.r1.toMonoidHom z = b :=
  (f.lift_mu hn).r1.lift_root (GerbBridge.root1 hn) e

lemma r2_lift_root (hn : IsUnit (n : Γ(Y, ⊤))) {a : Y.R2ˣ} {b : X.R2ˣ}
    (e : b ^ n = Units.map f.r2.toMonoidHom a) :
    ∃ z : Y.R2ˣ, z ^ n = a ∧ Units.map f.r2.toMonoidHom z = b :=
  (f.lift_mu hn).r2.lift_root (GerbBridge.root2 hn) e

lemma tlMap_lift_root (hn : IsUnit (n : Γ(Y, ⊤))) {L : Y.TL} {T : X.TL}
    (e : T ^ n = f.tlMap L) :
    ∃ S : Y.TL, S ^ n = L ∧ f.tlMap S = T :=
  f.r1_lift_root hn e

variable [Surjective f]

lemma detect_mu (hn : IsUnit (n : Γ(Y, ⊤))) : (Pass.detect n).Rings f := by
  refine Pass.rings _ f (inferInstanceAs (Surjective f)) fun x =>
    Pass.detect_units.mpr fun a e ha => ?_
  let b : (Mu.mu n Y).stalk (x.push f) :=
    ⟨Additive.ofMul a, congrArg Additive.ofMul e⟩
  have : b = 0 :=
    (Mu.muMap_bijective hn f x).injective (by
      rw [map_zero]
      exact Subtype.ext (congrArg Additive.ofMul ha))
  exact congrArg (fun c => Additive.toMul c.val) this

lemma tlMap_root_inj (hn : IsUnit (n : Γ(Y, ⊤))) {T T' : Y.TL}
    (e : T ^ n = T' ^ n) (h : f.tlMap T = f.tlMap T') : T = T' :=
  (f.detect_mu hn).r1.units_ext e h

lemma gerbMap_root_inj (hn : IsUnit (n : Γ(Y, ⊤))) {g g' : Y.Gerb}
    (e : g ^ n = g' ^ n) (h : f.gerbMap g = f.gerbMap g') : g = g' :=
  Subtype.ext ((f.detect_mu hn).r2.units_ext (a := g.unit) (b := g'.unit)
    (congrArg Gerb.unit e) (congrArg Gerb.unit h))

lemma lift_curv (hn : IsUnit (n : Γ(Y, ⊤))) {g : Y.Gerb} {L : Y.TL}
    (hL : L.curv = g ^ n) {T : X.TL} (hT : T.curv = f.gerbMap g)
    (e : T ^ n = f.tlMap L) :
    ∃ S : Y.TL, S.curv = g ∧ S ^ n = L ∧ f.tlMap S = T := by
  obtain ⟨S,rfl,rfl⟩ := f.tlMap_lift_root hn e
  rw [map_pow] at hL
  rw [curv_tlMap] at hT
  exact ⟨S, f.gerbMap_root_inj hn hL hT, rfl, rfl⟩

end AlgebraicGeometry.Scheme.Hom
