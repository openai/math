module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Molt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Fill

/-!
# Tangential action

Construct on each bark via a rooted filling. Compatibility with
morphisms, crossing and powers by uniqueness of the Puiseux matching.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Filter _root_.Topology Topology Plate CategoryTheory

namespace Bark

variable {B : Latch} (X : Bark B.R) (t : Tip B.U)

structure Graft (e : ℕ+) where
  Y : Bark (B.root e).A
  Z : Bark (B.root e).R
  root : Push (B.power e) X Z
  del : Push (B.root e).delete Y Z

lemma graft {e : ℕ+} (h : X.fan t ^ (e:ℕ) = 1) : Nonempty (X.Graft e) := by
  obtain ⟨Z,⟨r⟩⟩ := X.exists_push (B.power e)
  have hZ : Z.fan (t.root e) = 1 := by
    apply Equiv.ext
    intro y
    apply (r.pull (B.probe_power t e)).injective
    rw [r.fan_root, h]; rfl
  obtain ⟨Y,d,-⟩ := Filling.fill (t.root e) Z hZ
  exact ⟨⟨Y,Z,r,d⟩⟩

include t in
lemma exists_graft : ∃ e, Nonempty (X.Graft e) :=
  ⟨⟨orderOf (X.fan t),orderOf_pos _⟩, X.graft t (pow_orderOf_eq_one _)⟩

namespace Graft
variable {X} {e : ℕ+} (P : X.Graft e)

def tip : P.Y.Heart ≃ X.End t :=
  (P.del.meet (t.root e)).trans (P.root.pull (B.probe_power t e))

lemma resonates (g : B.G) (x) :
    Resonance t g (P.tip t x) (P.tip t (P.Y.dawn g x)) :=
  Resonance.power P.root (P.del.resonance (t.root e) g x)

end Graft

private lemma Resonance.of_hom {t : Tip B.U} {X Z : Bark B.R} (φ : X.web ⟶ Z.web)
    {g : B.G} {x x' : X.End t} (h : Resonance t g x x') :
    Resonance t g (φ.app _ x) (φ.app _ x') := by
  obtain ⟨f,rfl⟩ := Z.hom_full X B.minus.ardy φ
  exact h.hom Z f

private lemma perm_exists {E : Web B.R} (he : E.Representable) :
    ∃ ρ : B.G →* Equiv.Perm (E.F (B.probe t)),
      ∀ g (X : Bark B.R) (f : E ⟶ X.web) (x),
        Resonance t g (f.app _ x) (f.app _ (ρ g x)) := by
  obtain ⟨X,⟨u⟩⟩ := exists_iso he
  obtain ⟨e,⟨P⟩⟩ := X.exists_graft t
  let v := Web.isoApp u (B.probe t)
  let j := (P.tip t).trans v.symm
  refine ⟨j.permCongrHom.toMonoidHom.comp P.Y.dawn,fun g Y f x => ?_⟩
  change Resonance t g _ (f.app _ (j (P.Y.dawn g (j.symm x))))
  obtain ⟨y,rfl⟩ := j.surjective x
  rw [j.symm_apply_apply]
  exact Resonance.of_hom (u.inv ≫ f) (P.resonates t g y)

private def twang : B.G →* Track (B.probe t) where
  toFun g :=
    { act := fun _ he => (perm_exists t he).choose g
      naturality := by
        intro E F f he hf x
        obtain ⟨X,⟨u⟩⟩ := exists_iso hf
        apply (Web.isoApp u _).injective
        exact ((perm_exists t he).choose_spec g X (f ≫ u.hom) x).unique
          ((perm_exists t hf).choose_spec g X u.hom _) }
  map_one' := Trail.ext fun E he => (perm_exists t he).choose.map_one
  map_mul' g g' := Trail.ext fun E he => (perm_exists t he).choose.map_mul g g'

private lemma resonates_twang (g : B.G) (x : X.End t) :
    Resonance t g x ((twang t g).act _ X.rep x) :=
  (perm_exists t X.rep).choose_spec g X (𝟙 _) x

private lemma eventually_twang (g : B.G) :
    ∀ᶠ g' in 𝓝 g, (twang t g').act _ X.rep = (twang t g).act _ X.rep := by
  obtain ⟨e,⟨P⟩⟩ := X.exists_graft t
  have h (g : B.G) (x) : (twang t g).act _ X.rep (P.tip t x) = P.tip t (P.Y.dawn g x) :=
    (X.resonates_twang t g _).unique (P.resonates t g x)
  have hc : ∀ᶠ g' in 𝓝 g, P.Y.dawn g' = P.Y.dawn g :=
    (B.root e).continuous_centerGal.continuousAt.tendsto.eventually (Trail.eventually_act _ P.Y.rep)
  filter_upwards [hc] with g' hg'
  apply Equiv.ext
  intro y
  obtain ⟨x,rfl⟩ := (P.tip t).surjective y
  rw [h,h,hg']

lemma push_act {R S : Type} [CommRing R] [CommRing S] {i : R →+* S}
    {X : Bark R} {Y : Bark S} (p : Push i X Y)
    {a b : S →+* ℂ} (q : Trail a b) (y) :
    (q.map i).act _ X.rep (p.iso.hom.app _ y) =
      p.iso.hom.app _ (q.act _ Y.rep y) :=
  (q.naturality p.iso.hom _ (X.rep.bc _) y).symm

private lemma delete_twang (g : B.G) (Y : Bark B.A) (y) :
    ((B.cross t).pull ((twang t g).map B.delete)).act _ Y.rep y = Y.dawn g y := by
  obtain ⟨X,⟨p⟩⟩ := Y.exists_push B.delete
  have h : (twang t g).act _ X.rep (p.meet t y) = p.meet t (Y.dawn g y) :=
    (X.resonates_twang t g _).unique (p.resonance t g y)
  apply ((B.cross t).act _ Y.rep).injective
  rw [Trail.pull_act, ← B.crossFiber_eq]
  let a := ((twang t g).map B.delete).act _ Y.rep
  calc
    _ = a (p.iso.hom.app _ (p.meet t y)) := congrArg a (p.meet_cross t y).symm
    _ = p.iso.hom.app _ (p.meet t (Y.dawn g y)) :=
      (push_act p (twang t g) (p.meet t y)).trans (congrArg (p.iso.hom.app _) h)
    _ = _ := p.meet_cross t (Y.dawn g y)

private lemma power_twang (g : B.G) (e : ℕ+) (x) :
    ((twang (t.root e) g).map (B.power e)).act _ X.rep x =
      ((Trail.ofEq (B.probe_power t e)).pull (twang t g)).act _ X.rep x := by
  obtain ⟨Y,⟨p⟩⟩ := X.exists_push (B.power e)
  obtain ⟨y,rfl⟩ := (Web.isoApp p.iso _).surjective x
  apply ((Trail.ofEq (B.probe_power t e)).act _ X.rep).injective
  rw [Trail.pull_act,Trail.ofEq_act]
  refine (congrArg (X.web.cast _) (push_act p _ y)).trans ?_
  exact (Resonance.power p (Y.resonates_twang (t.root e) g y)).unique (X.resonates_twang t g _)

theorem hollow_exists : Nonempty Hollow :=
  ⟨{ tg := fun _ => twang
     continuous := fun _ t => Trail.continuous_cover fun g {_} _ {_} hf =>
       (ofCover hf).eventually_twang t g
     delete := fun _ t g => Trail.ext_cover fun hf =>
       Equiv.ext (delete_twang t g (ofCover hf))
     power := fun _ t g e => Trail.ext_cover fun hf =>
       Equiv.ext ((ofCover hf).power_twang t g e) }⟩


lemma Graft.tangent {X : Bark B.R} {e : ℕ+} (P : X.Graft e)
    (H : Hollow) (g : B.G) (y) :
    (H.tg B t g).act _ X.rep (P.tip t y) = P.tip t (P.Y.dawn g y) := by
  let φ := P.del.iso.symm ≪≫ P.root.iso
  have h x : B.fromCenter t e φ x = P.tip t x := by
    change X.web.cast (B.probe_power t e) (P.root.iso.hom.app _
      (P.del.iso.inv.app _ ((B.root e).crossFiber (t.root e) P.Y.web x))) = _
    rw [← P.del.meet_cross, Web.hom_inv_app]
    rfl
  rw [← h,← H.fromCenter B t g e X.rep P.Y.rep,h]
  rfl
end Bark
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
