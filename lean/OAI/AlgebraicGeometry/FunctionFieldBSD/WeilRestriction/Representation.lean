module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Model

/-!
## Existence of Weil restriction

Starting with the representing scheme (`Probe.Universal`), we build its
group structure by transferring along the bijections with G-sections on
the upstairs test schemes. The group is defined on affine testers, and
agrees on arbitrary testers by naturality.
-/

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Res.Probe

variable {X Y Z T T' U U' : Scheme.{0}} {f : Y ⟶ X} {G : AGp Y}
  {t : T ⟶ X} {t' : T' ⟶ X} {u : U ⟶ Y} {u' : U' ⟶ Y}

def value (x : Probe f G.alg.π Z) (q : U ⟶ Z) (h : q ≫ x.t = u ≫ f) : Sec G u :=
  ⟨x.ev q u h, x.ev_over ..⟩

namespace Universal

variable {x : Probe f G.alg.π Z} (m : x.Universal)

include m in
lemma injective {g : U ⟶ T} (sq : IsPullback g u t f)
    {a b : T ⟶ Z} (ha : a ≫ x.t = t) (hb : b ≫ x.t = t)
    (e : x.value (u := u) (g ≫ a) (by rw [Category.assoc, ha, sq.w]) =
      x.value (g ≫ b) (by rw [Category.assoc, hb, sq.w])) :
    a = b := by
  subst t
  refine (m (x.pull b)).unique (ext_ev hb.symm sq ?_) rfl
  rw [pull_ev, pull_ev]
  exact congrArg Sec.hom e

include m in
lemma surjective {g : U ⟶ T} (sq : IsPullback g u t f) (s : Sec G u) :
    ∃ (a : T ⟶ Z) (ha : a ≫ x.t = t),
      x.value (g ≫ a) (by rw [Category.assoc, ha, sq.w]) = s := by
  obtain ⟨y, hy, e⟩ := exists_ev sq s.hom s.over
  obtain ⟨a, rfl, -⟩ := m y
  rw [pull_ev] at e
  exact ⟨a, hy, Sec.ext e⟩

lemma natural {q : U ⟶ Z} (h : q ≫ x.t = u ≫ f)
    {q' : U' ⟶ Z} (h' : q' ≫ x.t = u' ≫ f)
    (b : U' ⟶ U) (hb : b ≫ u = u') (w : b ≫ q = q') :
    Sec.pull b hb (x.value q h) = x.value q' h' :=
  Sec.ext (x.comp_ev q u h b w hb)

variable [IsSFT x.t] {R R' : Type} [CommRing R] [CommRing R'] {z : X.pt R} {z' : X.pt R'}

abbrev alg (x : Probe f G.alg.π Z) [IsSFT x.t] : SFT X := ⟨Z,x.t⟩

def val (x : Probe f G.alg.π Z) [IsSFT x.t]
    (g : U ⟶ Sp R) (h : g ≫ z.hom = u ≫ f) (p : (alg x).pt z) : Sec G u :=
  x.value (g ≫ p.val.hom) (by
    have e : p.val.hom ≫ x.t = z.hom := congrArg Scheme.pt.hom p.property
    rw [Category.assoc, e, h])

def equiv (m : x.Universal) (z : X.pt R) :
    (alg x).pt z ≃ Sec G (pullback.snd z.hom f) :=
  Equiv.ofBijective (val x _ pullback.condition) (by
    constructor
    · intro p p' h
      exact Subtype.ext (Scheme.pt.ext (m.injective (.of_hasPullback z.hom f)
        (congrArg Scheme.pt.hom p.property) (congrArg Scheme.pt.hom p'.property) h))
    · intro s
      obtain ⟨a, ha, e⟩ := m.surjective (.of_hasPullback z.hom f) s
      exact ⟨⟨⟨a⟩, Scheme.pt.ext ha⟩, e⟩)

lemma val_add (g : U ⟶ Sp R) (h : g ≫ z.hom = u ≫ f) (p p' : (alg x).pt z) :
    letI := (m.equiv z).addCommGroup
    val x g h (p + p') = val x g h p + val x g h p' := by
  let e := m.equiv z
  let := e.addCommGroup
  have eq (p) : val x g h p =
      Sec.pull _ (pullback.lift_snd _ _ h) (e p) := by
    change _ = Sec.pull _ _ (val x _ pullback.condition p)
    unfold val
    exact (natural _ _ _ _ (pullback.lift_fst_assoc ..)).symm
  rw [eq, eq, eq, ← map_add]
  exact congrArg _ (e.apply_symm_apply _)

lemma val_transfer (φ : R →+* R') (s : z.map φ = z')
    (g : U ⟶ Sp R') (h : g ≫ z'.hom = u ≫ f) (p : (alg x).pt z) :
    val x g h (AGp.transferPt _ φ s p) =
      val x (g ≫ Sp.map φ) (by subst z'; rw [Category.assoc]; exact h) p :=
  Sec.ext (x.ev_congr (Category.assoc ..).symm rfl)

def group (m : x.Universal) : AGp X where
  alg := alg x
  grp z := (m.equiv z).addCommGroup
  naturality φ s p q := by
    apply (m.equiv _).injective
    change val x _ pullback.condition _ = val x _ pullback.condition _
    rw [m.val_add, val_transfer, val_transfer, val_transfer, m.val_add]

def sectionVal (g : U ⟶ T) (h : g ≫ t = u ≫ f) (a : Sec m.group t) : Sec G u :=
  x.value (g ≫ a.hom) (by
    change (g ≫ a.hom) ≫ m.group.alg.π = _
    rw [Category.assoc, a.over, h])

lemma sectionVal_add (g : U ⟶ T) (h : g ≫ t = u ≫ f) (a b : Sec m.group t) :
    m.sectionVal g h (a+b) = m.sectionVal g h a + m.sectionVal g h b := by
  apply Sec.ext_pt
  intro R _ p
  have hp : 𝟙 _ ≫ (t.pt (g.pt p)).hom = (u.pt p).hom ≫ f := by
    change 𝟙 _ ≫ (p.hom ≫ g) ≫ t = (p.hom ≫ u) ≫ f
    rw [Category.id_comp, Category.assoc, h, Category.assoc]
  have e (a) : Sec.pull p.hom (show p.hom ≫ u = (u.pt p).hom from rfl)
        (m.sectionVal g h a) =
      val x _ hp (Sec.atPt (g.pt p) rfl a) := by
    unfold sectionVal val
    apply natural
    rw [Category.id_comp]
    exact (Category.assoc p.hom g a.hom).symm
  apply congrArg Sec.toPt
  rw [map_add, e, e, e, map_add]
  exact m.val_add ..

def res (m : x.Universal) : WeilRes f m.group G where
  proj g h := AddMonoidHom.mk' (m.sectionVal g h) (m.sectionVal_add g h)
  natural h h' a b ha hb w s := by
    change m.sectionVal _ h' _ = Sec.pull _ hb (m.sectionVal _ h s)
    unfold sectionVal
    symm
    apply natural
    exact (Category.assoc b _ s.hom).symm.trans
      ((congrArg (fun j => j ≫ s.hom) w.symm).trans (Category.assoc _ a s.hom))
  bijective sq := by
    constructor
    · intro a b e
      exact Sec.ext (m.injective sq a.over b.over e)
    · intro s
      obtain ⟨a,ha,e⟩ := m.surjective sq s
      exact ⟨⟨a,ha⟩,e⟩

end Universal
end Res.Probe

public instance : WeilTheory where
  exists_res f _ _ G _ := by
    obtain ⟨_, x, m, _, _, _⟩ := Res.exists_scheme f G.alg.π
    have : IsSFT x.t := by constructor
    exact ⟨_, ⟨m.res⟩⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD
