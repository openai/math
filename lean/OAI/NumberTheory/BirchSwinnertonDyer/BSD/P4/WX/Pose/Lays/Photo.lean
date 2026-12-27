module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.SailBand

/-!
# Window photograph at a band

In full and ordinary mark conventions, the sending map on arrows
in the section categories; compatibility with composition and
addition, and thus also scaling by a natural number. We include
the `AQ` version used to develop the horizontal insertion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.WX.Pose.Lays

open P2 SharedCat

attribute [local irreducible] Γ Γmap
attribute [local instance_reducible] QSlot Matrix.map Matrix.of Equiv.refl

variable {C : Context} {W : WX C} {p q r : W.Pose}
variable {X Y Z : W.α → Ribbon}
variable (x : p.Lays X) (y : q.Lays Y) (z : r.Lays Z)
variable (v : W.Plc) {a b c : W.Cap} {k k' k'' : W.Depth}

abbrev frameIso (l) (h : v.get a = -k) :
    x.cabinR v a (l-k) ≅ x.cabinB v k l :=
  x.records.valid.coreBand v a k l h

lemma frameIso_single (k l) :
    (x.frameIso v l (v.get_single (-k))).hom = 𝟙 _ :=
  x.records.valid.toBand_single v k l

lemma frameIso_up (l) (ha : v.get a = -k) (hb : v.get b = -k) (ab : a ≤ b) :
    (Γ _).map (homOfLE (x.top_mono ab)) ≫ (x.frameIso v l hb).hom = (x.frameIso v l ha).hom :=
  x.records.valid.coreUp_band v l ha hb ab

abbrev peek (k l i) := (x.records.capturesB v k l).sees i

def shutter (k l k' l') (i)
    (f : x.cabinB v k l ⟶ y.cabinB v k' l') :
    (((X i).wide C).band (v i)).B (k i) (l i) ⟶
      (((Y i).wide C).band (v i)).B (k' i) (l' i) :=
  (x.peek v k l i).send (y.peek v k' l' i) f

lemma shutter_comp (k l k' l' k'' l'' i) (f : x.cabinB v k l ⟶ y.cabinB v k' l')
    (g : y.cabinB v k' l' ⟶ z.cabinB v k'' l'') :
    x.shutter z v k l k'' l'' i (f ≫ g) =
      x.shutter y v k l k' l' i f ≫ y.shutter z v k' l' k'' l'' i g :=
  Box.SeesG.send_comp (x.peek v k l i) (y.peek v k' l' i) (z.peek v k'' l'' i) f g

lemma shutter_add (k l k' l' i) (f g : x.cabinB v k l ⟶ y.cabinB v k' l') :
    x.shutter y v k l k' l' i (f + g) =
      x.shutter y v k l k' l' i f + x.shutter y v k l k' l' i g := by
  have h (f) : (x.records.capturesB v k l).Lifts (y.records.capturesB v k' l') f
      (fun i => x.shutter y v k l k' l' i f) := fun _ => rfl
  exact (h f).add (h g) i

variable (l l' l'' : W.Depth) (ha : v.get a = -k) (hb : v.get b = -k')
  (hc : v.get c = -k'') (i : W.α)

def photo
    (f : x.cabinR v a (l-k) ⟶ y.cabinR v b (l'-k')) :
    (((X i).wideQ C).band (v i)).B (k i) (l i) ⟶
      (((Y i).wideQ C).band (v i)).B (k' i) (l' i) :=
  C.Q.map (x.shutter y v k l k' l' i
    ((x.frameIso v l ha).inv ≫ f ≫ (y.frameIso v l' hb).hom))

lemma photo_single (k k') (f : x.cabinB v k l ⟶ y.cabinB v k' l') :
    x.photo y v l l' (v.get_single _) (v.get_single _) i f =
      C.Q.map (x.shutter y v k l k' l' i f) := by
  unfold photo
  refine congrArg _ (congrArg _ ?_)
  rw [Iso.inv_comp_eq]
  rw [frameIso_single, frameIso_single]
  exact (Category.comp_id f).trans (Category.id_comp f).symm

lemma photo_comp
    (f : x.cabinR v a (l-k) ⟶ y.cabinR v b (l'-k'))
    (g : y.cabinR v b (l'-k') ⟶ z.cabinR v c (l''-k'')) :
    x.photo z v l l'' ha hc i (f ≫ g) =
      x.photo y v l l' ha hb i f ≫ y.photo z v l' l'' hb hc i g := by
  unfold photo
  rw [← C.Q.map_comp, ← shutter_comp]
  simp

variable (f : x.cabinR v a (l-k) ⟶ y.cabinR v b (l'-k'))

lemma photo_add (g) :
    x.photo y v l l' ha hb i (f + g) =
      x.photo y v l l' ha hb i f + x.photo y v l l' ha hb i g := by
  unfold photo
  rw [Preadditive.add_comp, Preadditive.comp_add, shutter_add, C.Q.map_add]

lemma photo_nsmul (n : ℕ) :
    x.photo y v l l' ha hb i (n • f) = n • x.photo y v l l' ha hb i f :=
  map_nsmul (AddMonoidHom.mk' _ (photo_add x y v l l' ha hb i)) n f

lemma photo_increase {a' b' : W.Cap} (ha' : v.get a' = -k) (hb' : v.get b' = -k')
    (f' : x.cabinR v a' (l-k) ⟶ y.cabinR v b' (l'-k'))
    (aa : a ≤ a') (bb : b ≤ b')
    (sq : f ≫ (Γ _).map (homOfLE (y.top_mono bb)) =
      (Γ _).map (homOfLE (x.top_mono aa)) ≫ f') :
    x.photo y v l l' ha hb i f = x.photo y v l l' ha' hb' i f' := by
  unfold photo
  refine congrArg _ (congrArg _ ?_)
  rw [Iso.inv_comp_eq, ← y.frameIso_up v l' hb hb' bb,
      ← x.frameIso_up v l ha ha' aa,
      Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc]
  exact (congrArg (· ≫ _) sq).trans (Category.assoc ..)

/-- For unary unshifted Sat formulas at identical marks, photo
is independent of the away caps. -/
lemma photo_constant (a' : W.Cap) (ha' : v.get a' = -k)
    (same : ∀ a, x.top a + 0 ≤ y.top a)
    (u : Sat (x.sysR v (l-k)) (y.sysR v (l-k)) 0) :
    x.photo y v l l ha ha i (u.Γ.app _ _ (same a)) =
      x.photo y v l l ha' ha' i (u.Γ.app _ _ (same a')) := by
  let c := a ⊔ a'
  have hc : v.get c = -k := by
    change v.get a ⊔ v.get a' = -k
    rw [ha,ha',sup_idem]
  trans x.photo y v l l hc hc i (u.Γ.app _ _ (same c))
  · exact photo_increase _ _ _ _ _ _ _ _ _ _ _ _ le_sup_left le_sup_left (by rw [Sat.post, Sat.pre])
  · symm
    exact photo_increase _ _ _ _ _ _ _ _ _ _ _ _ le_sup_right le_sup_right (by rw [Sat.post, Sat.pre])

lemma photo_motion (m : Moves X Y) (h : x.OnR y v l l' ha hb
    (fun i => (m i).localMap (v i)) f) :
    let n := (m i).toQ.localMap (v i)
    ∃ (s : n.Allows (k i) (k' i)) (t : n.Allows (l i) (l' i)),
      x.photo y v l l' ha hb i f = n.app s t := by
  refine ⟨(h.start i).push C.Q _ _, (h.stop i).push C.Q _ _, ?_⟩
  exact (congrArg C.Q.map (h.onB.lifts i)).trans
    (Wide.Band.Hom.push_app _ _ _ _ (h.start i) (h.stop i)).symm

end BSD.P4.WX.Pose.Lays

end OAI.NumberTheory.BirchSwinnertonDyer
