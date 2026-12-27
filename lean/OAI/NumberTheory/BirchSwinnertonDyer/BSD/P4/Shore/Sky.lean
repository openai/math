module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Cloud
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Signal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Board
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.MixedDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Read.Basic

/-!
# Clouds high in the sky
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

variable {R : Realization}

open MixedCat
variable {q r t : ℝ} {a b : Caps}

section
variable (X : Shore R)

abbrev skyB := (cirrus R).obj X.B
abbrev skyL (q) := (cirrus R).obj (X.LA q arch)
abbrev skyE (q : ℝ) (a : Caps) := (low R).obj (R.W.extend.obj ((X.X q).E a))

def skyBeta (q) : X.skyL q ⟶ X.skyB := (cirrus R).map (X.beta q)

def flare (ha : (X.X q).High a) : X.skyE q a ⟶ X.skyL q :=
  (cirrus R).map ((X.sea q).expand arch ha)

def opn (ha : (X.X q).High a) : X.skyE q a ⟶ X.skyB :=
  X.flare ha ≫ X.skyBeta q

lemma mat_skyBeta (q) : (X.skyBeta q).mat = (X.playback.β q).mat :=
  congrArg MatSystem.Hom.mat (X.litBeta q)

lemma mat_flare (ha : (X.X q).High a) :
    (X.flare ha).mat = (X.playback.expand ha).mat :=
  congrArg MatSystem.Hom.mat (X.litExpand ha)


lemma mat_opn (ha : (X.X q).High a) :
    (X.opn ha).mat = (X.playback.openCol ha).mat := by
  rw [opn,MatSystem.mat_comp,X.mat_flare,X.mat_skyBeta]
  rfl

lemma skyBeta_forward (q) (m) : Forward m m (X.skyBeta q) := fun _ _ hx hy => by
  rw [X.mat_skyBeta]
  exact ((X.playback.β_drop q).allows (by simp)).eq_zero hx hy

lemma flare_above (ha : (X.X q).High a) {m : ℤ} (s : (m:ℝ) ≤ -a arch) :
    Above m (X.flare ha) := fun _ _ p => by
  rw [X.mat_flare]
  exact ((X.playback.atQ q).expand_allows arch ha s).eq_zero le_rfl p

lemma opn_above (ha : (X.X q).High a) {m : ℤ} (s : (m:ℝ) ≤ -a arch) :
    Above m (X.opn ha) :=
  (X.flare_above ha s).post (X.skyBeta_forward q m)

@[reassoc] lemma embed_opn (hb : (X.X q).High b) (e : Below b a) :
    (cirrus R).map (X.embed q a hb e) ≫ (cirrus R).map (X.β q a) = X.opn hb := by
  rw [← Functor.map_comp,X.embed_β,Functor.map_comp]
  rfl


end

def Two (w : Place ℚ) (a : Caps) := ∀ x, x ≠ arch → x ≠ w → a x = 0

section
variable {X : Shore R} {Z : Cloud R}
open XTide

lemma opn_ext_two {f g : X.skyB ⟶ Z}
    (r : ℝ) {w : Place ℚ} (hw : w ≠ arch)
    (h : ∀ {q a} (ha : (X.X q).High a), r ≤ q → Two w a →
      X.opn ha ≫ f = X.opn ha ≫ g) : f = g := by
  have d := ((X.play.bStack (.const _ r) (fun _ => Scope.one r)).rich_supp
    (fun _ _ => trivial) hw).detects ()
  refine d.mixed_ext (Y:=Z.seq) fun p =>
    ⟨0,X.opn p.val.high,fun j => ?_,h p.val.high p.val.t.property p.property⟩
  rw [X.mat_opn]

lemma opn_ext {f g : X.skyB ⟶ Z}
    (r : ℝ)
    (h : ∀ {q a} (ha : (X.X q).High a), r ≤ q →
      X.opn ha ≫ f = X.opn ha ≫ g) : f = g :=
  opn_ext_two r (other_ne arch) fun ha l _ => h ha l

lemma flare_ext {f g : X.skyL q ⟶ Z}
    (h : ∀ {a} (ha : (X.X q).High a), X.flare ha ≫ f = X.flare ha ≫ g) : f = g := by
  have d := ((X.play.lStack (.const _ q) (fun _ => Scope.one q)).rich (fun _ _ => trivial)).detects ()
  refine d.mixed_ext (Y:=Z.seq) fun p => ⟨0,X.flare p.high,?_,h p.high⟩
  intro; rw [X.mat_flare]

private lemma splice_tail {A B : Cloud R} {s : A ⟶ B} {f g : B ⟶ Z} {m}
    (a : Above m s) (h : s ≫ f = s ≫ g) :
    (s ≫ B.tailProj m) ≫ B.tailIncl m ≫ f =
    (s ≫ B.tailProj m) ≫ B.tailIncl m ≫ g := by
  rw [Category.assoc,Category.assoc,tailProj,tailIncl,cutProj_incl_assoc,cutProj_incl_assoc,
      a.post_late_assoc,a.post_late_assoc,h]

lemma opn_ext_tailIncl {f g : X.skyB ⟶ Z}
    (r : ℝ) (m : ℤ)
    (h : ∀ {q a} (ha : (X.X q).High a), r ≤ q → (m:ℝ) ≤ -a arch →
      X.opn ha ≫ f = X.opn ha ≫ g) :
    X.skyB.tailIncl m ≫ f = X.skyB.tailIncl m ≫ g := by
  have d := ((X.play.bStack (.const _ r) (fun _ => Scope.tail r m)).rich_tail
    (.const _ (m:ℝ)) (fun _ => le_rfl)).detects ()
  refine d.mixed_ext (Y:=Z.seq) fun p => ⟨0,X.opn p.high ≫ X.skyB.tailProj m,?_,?_⟩
  · intro j
    rw [MatSystem.mat_comp,X.mat_opn]
    rfl
  · exact splice_tail (X.opn_above _ p.starts) (h p.high p.t.property p.starts)

lemma flare_ext_tailIncl {f g : X.skyL q ⟶ Z} (m : ℤ)
    (h : ∀ {a} (ha : (X.X q).High a), (m:ℝ) ≤ -a arch →
      X.flare ha ≫ f = X.flare ha ≫ g) :
    (X.skyL q).tailIncl m ≫ f = (X.skyL q).tailIncl m ≫ g := by
  have d := ((X.play.lStack (.const _ q) (fun _ => Scope.tail q m)).rich_tail
    (.const _ (m:ℝ)) (fun _ => le_rfl)).detects ()
  refine d.mixed_ext (Y:=Z.seq) fun p => ⟨0,X.flare p.high ≫ (X.skyL q).tailProj m,?_,?_⟩
  · intro j
    rw [MatSystem.mat_comp,X.mat_flare]
    rfl
  · exact splice_tail (X.flare_above _ p.starts) (h p.high p.starts)

lemma post_tail {A B : Cloud R} {s : A ⟶ B} {f g : B ⟶ Z} {m}
    (a : Above m s) (h : B.tailIncl m ≫ f = B.tailIncl m ≫ g) :
    s ≫ f = s ≫ g := by
  rw [← a.post_late,late,← cutProj_incl]
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,h]

lemma cirrus_ext {f g : (cirrus R).obj (X.Γ t a) ⟶ Z}
    (e : ∀ {b} hb (p : Below b a),
      (cirrus R).map (X.embed t a hb p) ≫ f = (cirrus R).map (X.embed t a hb p) ≫ g) :
    f = g :=
  cirrus_ιCore_ext fun x => by
    rw [← Atlantic.gen_embed,Functor.map_comp,Category.assoc,Category.assoc,
      e _ (below_of_covers (((X.sea t).model sky a arch_mem).genCovers x))]

end


section
variable (X : Shore R)

abbrev highTide := X.deck.toTide.push (low R)

def shunt (h : q ≤ r) (ha : (X.X q).High a) (ha' : (X.X r).High a) :
    X.skyE q a ⟶ X.skyE r a := X.highTide.alpha h ha ha'

def liftPole (ha : (X.X q).High a) (e : a ≤ b) : X.skyE q a ⟶ X.skyE q b :=
  (X.highTide.X q).inc ha e

lemma shunt_eq (h : q ≤ r) (ha : (X.X q).High a) (ha' : (X.X r).High a) :
    X.shunt h ha ha' = (low R).map (R.W.extend.map (X.alpha h ha ha')) := by
  rw [shunt,Tide.push_alpha]
  exact congrArg _ (Tide.push_alpha ..)

lemma liftPole_eq (ha : (X.X q).High a) (e : a ≤ b) :
    X.liftPole ha e = (low R).map (R.W.extend.map ((X.X q).inc ha e)) := rfl


lemma mat_shunt (h : q ≤ r) (ha : (X.X q).High a) (ha' : (X.X r).High a) :
    (X.shunt h ha ha').mat = (DSeq.coreMap (X.spindrift.alpha h ha ha')).mat := by
  rw [X.shunt_eq]
  exact congrArg (fun f => (DSeq.coreMap f).mat)
    (X.toTide.push_alpha (realA R) h ha ha').symm

@[reassoc]
lemma shunt_opn (h : q ≤ r) (ha : (X.X q).High a) (ha' : (X.X r).High a) :
    X.shunt h ha ha' ≫ X.opn ha' = X.opn ha := by
  apply MatSystem.hom_ext
  rw [MatSystem.mat_comp,X.mat_shunt,X.mat_opn,X.mat_opn]
  exact congrArg DSeq.Hom.mat (X.playback.α_openCol h ha ha')


@[reassoc] lemma liftPole_flare (ha : (X.X q).High a) (e : a ≤ b) :
    X.liftPole ha e ≫ X.flare (ha.mono e) = X.flare ha := by
  apply MatSystem.hom_ext
  rw [MatSystem.mat_comp,X.mat_flare,X.mat_flare]
  exact congrArg DSeq.Hom.mat ((X.playback.atQ q).inc_expand arch ha e)

@[reassoc] lemma liftPole_opn (ha : (X.X q).High a) (e : a ≤ b) :
    X.liftPole ha e ≫ X.opn (ha.mono e) = X.opn ha :=
  X.liftPole_flare_assoc ha e _

abbrev opener : X.highTide.Form X.skyB where
  atE _ _ ha := X.opn ha
  inc_atE _ := X.liftPole_opn
  alpha_atE := X.shunt_opn

variable {X}

namespace Chart

variable (A : X.Chart) (h : q ≤ r)

abbrev skyK := (low R).obj (A.K h)
def look (ha : (X.X t).High a) : X.skyE t a ⟶ A.skyK h :=
  (low R).map ((A.read h).atE t ha)

abbrev reader : X.highTide.Form (A.skyK h) :=
  (A.read h).push (low R)

lemma mat_look (ha : (X.X t).High a) :
    (A.look h ha).mat = (DSeq.coreMap ((A.real.read h).atE t ha)).mat := rfl

lemma look_lo (ha : (X.X q).High a) : A.look h ha = 0 := by
  rw [look,(A.step h).read_lo,Functor.map_zero]

@[reassoc]
lemma shunt_look {t'} (e : t ≤ t') (ha : (X.X t).High a) (ha' : (X.X t').High a) :
    X.shunt e ha ha' ≫ A.look h ha' = A.look h ha :=
  (A.reader h).alpha_atE e ha ha'


@[reassoc]
lemma liftPole_look (ha : (X.X t).High a) (e : a ≤ b) :
    X.liftPole ha e ≫ A.look h (ha.mono e) = A.look h ha :=
  (A.reader h).inc_atE t ha e

end Chart

end

namespace Tame

variable {I : Type} {u s : I → ℝ} {X : I → Shore R} {a : I → Caps}

lemma skyBeta (g : Tame u X) (ms : Poly u s) :
    Bill u 1 fun i => (X i).skyBeta (s i) := by
  rw [Bill.one]
  have e := funext fun i => (X i).mat_skyBeta (s i)
  rw [e]
  exact (g.play.β ms).mixed_drop (.const ..) fun i => (X i).playback.β_drop _

lemma skyB (g : Tame u X) : Format u (fun i => (X i).skyB.seq.toShape) :=
  (g.skyBeta (.const _ 0)).target


lemma flare (g : Tame u X) (ms : Poly u s)
    (ma : SmallPole Place.sizeR u a)
    (ha : ∀ i, ((X i).X (s i)).High (a i)) (p : Poly u fun i => a i arch) :
    Bill u 1 fun i => (X i).flare (ha i) := by
  rw [Bill.one,funext fun i => (X i).mat_flare (ha i)]
  exact (g.play.expand ms ma ha).mixed_drop (p.add (.const ..)) fun i =>
    ((X i).playback.atQ _).expand_drop arch (ha i)

lemma opn (g : Tame u X) (ms : Poly u s)
    (ma : SmallPole Place.sizeR u a)
    (ha : ∀ i, ((X i).X (s i)).High (a i)) (p : Poly u fun i => a i arch) :
    Bill u 1 fun i => (X i).opn (ha i) :=
  (g.flare ms ma ha p).comp (g.skyBeta ms)

lemma liftPole (g : Tame u X) (ms : Poly u s) {b}
    (ma : SmallPole Place.sizeR u a) (mb : SmallPole Place.sizeR u b)
    (ha : ∀ i, ((X i).X (s i)).High (a i)) (e : a ≤ b) :
    Bill u 1 fun i => (X i).liftPole (ha i) (e i) := by
  simp only [liftPole_eq]
  exact low_A_bill ((g.frame ms).obj.here.inc ma mb ha e)

end Tame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore
