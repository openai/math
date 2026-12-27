module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Words
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Direct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Badge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Token
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.OpsPorts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Rigged short exact sequences

We work on sensed objects with rigs. So all our maps are here;
we prove liftability. The emphasis:

* induced rig on a cokernel;
* section/retraction in a flag;
* lifted iso via a split square;
* division consequence for marker rigs.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Double.CoverM.Play

open _root_.CategoryTheory CategoryTheory Limits

variable {P C : Type*} [Category* P] [Category* C] [Abelian C] {F : P ⥤ C}
variable {x y z t : C}

structure Layer (X : Rig F x) (Y : Rig F y) (Z : Rig F z)
    (f : x ⟶ y) (g : y ⟶ z) : Prop where
  ses : IsSES f g
  lsm : X.LSM Y f
  lse : Y.LSE Z g

namespace Layer

open P2 in
theorem create [Preadditive P] [IsIdempotentComplete P] {G : Obj P ⥤ C}
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [(reps P ⋙ G).Faithful]
    {X : Rig G x} {Y : Rig G y} {f : x ⟶ y} {g : y ⟶ z}
    (hx : X.Represented) (hy : Y.Represented) (l : X.LSM Y f) (ses : IsSES f g) :
    ∃ Z : Rig G z, Layer X Y Z f g ∧ Z.Represented := by
  obtain ⟨f,rfl⟩ := l.lift
  have b : Badge X Y f g := ⟨hy,l.split_lift (hx.ap_injective hx) rfl,ses⟩
  exact ⟨_,⟨ses,l,b.lse_π⟩,b.represented⟩

variable {X : Rig F x} {Y : Rig F y} {Z : Rig F z} {f : x ⟶ y} {g : y ⟶ z}

lemma desc (L : Layer X Y Z f g)
    {T : Rig F t} {k : y ⟶ t} (l : Y.Lift T k) (h : f ≫ k = 0) :
    ∃ d, Z.Lift T d ∧ g ≫ d = k :=
  ⟨_,L.lse.lift_of_comp (by rwa [L.ses.g_desc]),L.ses.g_desc k h⟩

variable [Preadditive P] [F.Additive]
open Preadditive

lemma complement (L : Layer X Y Z f g)
    {s : z ⟶ y} (l : Z.Lift Y s) (e : s ≫ g = 𝟙 z) :
    ∃ p, Y.Lift X p ∧ p ≫ f = 𝟙 y - g ≫ s ∧ f ≫ p = 𝟙 x := by
  have d := L.ses.lift_f (𝟙 y - g ≫ s) (by simp [sub_comp,e])
  have := L.ses.mono
  refine ⟨_,L.lsm.lift_of_comp ?_,d,?_⟩
  · rw [d]
    exact Y.lift_id.sub (L.lse.lift.comp l)
  · rw [← cancel_mono f,Category.assoc,d]
    simp [comp_sub,reassoc_of% L.ses.zero]

variable {x' y' z' : C} {X' : Rig F x'} {Y' : Rig F y'} {Z' : Rig F z'}

/-- In a triple flag, split the quotient into successive quotients
(we only need the lifted maps both ways and the identity composite). -/
lemma flag {h : x ⟶ z} {u : z ⟶ x'} {v : y ⟶ y'} {w : z ⟶ z'}
    (L : Layer X Z X' h u) (M : Layer X Y Y' f v) (N : Layer Y Z Z' g w)
    (e : h = f ≫ g) :
    ∃ a b c d, X'.Lift Y' a ∧ Y'.Lift X' b ∧ X'.Lift Z' c ∧ Z'.Lift X' d ∧
      a ≫ b + c ≫ d = 𝟙 x' := by
  obtain ⟨t,lt,et⟩ := L.lse.exists_sec
  obtain ⟨s,ls,es⟩ := N.lse.exists_sec
  obtain ⟨p,lp,ep,-⟩ := N.complement ls es
  obtain ⟨b,lb,eb⟩ := M.desc (N.lsm.lift.comp L.lse.lift)
    (by rw [← Category.assoc, ← e, L.ses.zero])
  refine ⟨_,_,_,_,lt.comp (lp.comp M.lse.lift),lb,lt.comp N.lse.lift,ls.comp L.lse.lift,?_⟩
  simp only [Category.assoc, eb,reassoc_of% ep, sub_comp, Category.id_comp,
    ← comp_add, sub_add_cancel, et]

variable {f' : x' ⟶ y'} {g' : y' ⟶ z'}
variable {m n : C} {S : Rig F m} {T : Rig F n}

/-- A comparison along two widths induces lifted isomorphism of quotients
provided on the width *difference* terms the map is invertible.
```
 x → y → z
 ↓   ↓
 x'→ y'→ z'
 ↓   ↓
 m ≅ n
``` -/
lemma slider {a : x ⟶ x'} {b : y ⟶ y'} {i : x' ⟶ m} {j : y' ⟶ n}
    (L : Layer X Y Z f g) (L' : Layer X' Y' Z' f' g')
    (M : Layer X X' S a i) (N : Layer Y Y' T b j)
    {e : m ≅ n} (l : S.LIso T e)
    (u : a ≫ f' = f ≫ b) (v : f' ≫ j = i ≫ e.hom) :
    ∃ d, Z.LIso Z' d := by
  obtain ⟨s,ls,es⟩ := M.lse.exists_sec
  obtain ⟨p,-,ep,-⟩ := M.complement ls es
  obtain ⟨q,lq,eq,eq'⟩ := N.complement (l.inv.comp (ls.comp L'.lsm.lift))
    (by simp [v,reassoc_of% es])
  have := N.ses.mono
  have w : f' ≫ q = p ≫ f := by
    rw [← cancel_mono b, Category.assoc, eq, Category.assoc, ← u, reassoc_of% ep]
    simp [comp_sub, sub_comp, reassoc_of% v]
  obtain ⟨h,lh,eh⟩ := L.desc (N.lsm.lift.comp L'.lse.lift) (by
    rw [← reassoc_of% u]
    simp [L'.ses.zero])
  obtain ⟨k,lk,ek⟩ := L'.desc (lq.comp L.lse.lift) (by
    simp [reassoc_of% w,L.ses.zero])
  have := L.ses.epi
  have := L'.ses.epi
  refine ⟨⟨h,k,?_,?_⟩,lh,lk⟩
  · rw [← cancel_epi g,reassoc_of% eh]
    simp [ek,reassoc_of% eq']
  · rw [← cancel_epi g',reassoc_of% ek]
    simp [eh,reassoc_of% eq,sub_comp,L'.ses.zero]

end Layer

omit [Abelian C] in
lemma change_layer {f : x ⟶ y} {f' : z ⟶ t}
    {X : Rig F x} {Y : Rig F y} {Z : Rig F z} {T : Rig F t}
    (l : X.LSE Y f) (l' : Z.LSE T f') {e : x ≅ z} (i : X.LIso Z e)
    (j : y ≅ t) (w : e.hom ≫ f' = f ≫ j.hom) :
    Y.LIso T j :=
  ⟨l.lift_of_comp (by rw [← w]; exact i.hom.comp l'.lift),
    l'.lift_of_comp ((i.inv.comp l.lift).congr (by
      rw [← cancel_epi e.hom]; simp [reassoc_of% w]))⟩

open Preadditive in
lemma leftover {t' : C} {f : x ⟶ y} {g : y ⟶ z}
    {a : t ⟶ y} {b : y ⟶ t'}
    (s : IsSES f g) (k : ExactPair a b) [Mono a] (h : IsIso (f ≫ b)) :
    Nonempty (z ≅ t) := by
  have := s.epi
  let r := inv (f ≫ b)
  have e : f ≫ b ≫ r = 𝟙 _ := by rw [← Category.assoc]; exact IsIso.hom_inv_id _
  have e' : r ≫ f ≫ b = 𝟙 _ := IsIso.inv_hom_id _
  have p := s.g_desc (𝟙 y - b ≫ r ≫ f) (by
    rw [comp_sub,← Category.assoc (f := b),← Category.assoc,e]; simp)
  generalize s.desc _ _ = u at p
  have hb : Epi b := epi_of_epi f _
  have j : IsSES a b := ⟨k,inferInstance,hb⟩
  have q := j.lift_f u (by
    rw [← cancel_epi g, reassoc_of% p]
    simp [sub_comp,e'])
  generalize j.lift _ _ = v at q
  refine ⟨⟨v,a ≫ g,?_,?_⟩⟩
  · rw [← cancel_epi g, reassoc_of% q, reassoc_of% p]
    simp [sub_comp,s.zero]
  · rw [← cancel_mono a,Category.assoc,q,Category.assoc,p]
    simp [comp_sub,reassoc_of% k.zero]

end BSD.P4.Double.CoverM.Play

namespace BSD.P4.Double.CoverM.Play

/-!
## Rigged unit fractions

For `n > 0`, take an archimedean marker of duration `R.b / n`.
By `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Token.arch`, tensoring the basis
on `n` elements at empty support with this marker gives the unit.
At each sensor, `Stamp.power` identifies the direct sum of `n` copies
of the sensed marker with the unit.
-/

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short

variable {R : Realization} [R.World] {α : Type} {b : Budget α}
variable {B : α × ℕ → AxBlock ℝ Unit}

open Net


private lemma fit (b : Budget α) (n : ℕ) : Many.Fits b.bump (fun _ => n) :=
  Budget.Fits.const ..

private abbrev Nested (n : ℕ) (X : Obj (House R b.bump B)) : Prop :=
  Nonempty ((House.tensor (base B)).day.obj
    ((reps _).obj (Many.basis R basement (fit b n))) X ≅ vunit _)

private lemma basis_one :
    Nonempty (Many.basis R basement (fit b 1) ≅ vunit _) := by
  let e : Fin 1 ≃ Unit := ⟨fun _ => (),fun _ => 0,fun _ => Subsingleton.elim ..,fun _ => rfl⟩
  let S := fun i : α × ℕ => R.live (basement i).s
  let C := R.plot.ctrl b.bump S
  let x := Proj.free C (fun _ => Log.Shape.of (Fin 1)) (fit b 1)
  let y := Proj.free C 1 C.size_one
  suffices h : Nonempty (Proj.Relabel x y) from
    ⟨(R.plot.trivialization b.bump S).forget.mapIso h.some.iso⟩
  refine ⟨⟨fun _ => e,?_⟩⟩
  intro i p q
  have : p = q := @Subsingleton.elim (Fin 1) _ p q
  subst q
  exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm

variable {X : Obj (House R b.bump B)}

private def cancel {P : Type*} [Category* P] [Preadditive P] (G : P ⥤ P) [G.Additive]
    (h : G = 𝟭 P) (X : Obj P) : (Obj.change G).obj X ≅ X := by
  subst G
  exact (Obj.changeId P).app X

private lemma Nested.one (h : Nested 1 X) : Nonempty (X ≅ vunit _) := by
  exact ⟨((House.lunit (base B)).day.iso.app X ≪≫
    cancel (House.grow id .rfl (fun _ => le_rfl)) rfl X).symm ≪≫
    (House.tensor (base B)).day.iso ((reps _).mapIso basis_one.some.symm) (.refl X) ≪≫ h.some⟩


private lemma Nested.power {n} (h : Nested n X) (s : Sonde R b.bump B) :
    Nonempty ((⨁ fun _ : Fin n => (Obj.change s.change).obj X) ≅ vunit _) := by
  let Y := (Obj.change s.change).obj X
  let F := (s.tensor (base B)).day.right Y
  let Z := Many.obj R basement (fit b n) (s.withBlock basement)
  let e : F.obj Z ≅ vunit _ :=
    Pi.isoApp ((tensorSquare (base B)).app _ X) s ≪≫
      (Obj.change s.change).mapIso h.some ≪≫ (Vec.pushIso (Obj.change s.change)).symm
  let j : Z ≅ ⨁ fun _ : Fin n => vunit _ :=
    ((Many.copies R basement (fit b n)).power (s.withBlock basement)).some
  let G : s.sense.P ⥤ s.sense.P := s.grow (B := B) b.bump id (fun _ => le_rfl)
  have hg : G = 𝟭 _ := rfl
  have : G.Additive := by rw [hg]; infer_instance
  let l : F.obj (vunit _) ≅ Y := (s.lunit (base B)).day.iso.app Y ≪≫ cancel G hg Y
  exact ⟨(biproduct.mapIso (fun _ : Fin n => l)).symm ≪≫
    (F.mapBiproduct _).symm ≪≫ F.mapIso j.symm ≪≫ e⟩


structure Stamp (n : ℕ) {x : Seen R b.bump B} (r : Rig (saw R b.bump B) x) : Prop where
  one : n = 1 → ∃ f, r.LSM (Rig.unit R b.bump B) f
  power (s : Sonde R b.bump B) : Nonempty ((⨁ fun _ : Fin n => x s) ≅ vunit _)

private theorem Stamp.marker (n : ℕ) {x : Seen R b.bump B} {r : Rig (saw R b.bump B) x}
    {u : Cut (Ctrl b.bump.u ℝ)} {y : OTb b.bump Unit}
    (h : ∀ i, (n : ℝ) * u.val i = R.b)
    (e : Nonempty (r.rep ≅ Net.Token.roll R B [iarch () u] y)) :
    Stamp n r := by
  have k : Nested n r.rep :=
    ⟨(House.tensor (base B)).day.iso (.refl _) e.some ≪≫
      (Net.Token.arch R B (fit b n) y u h).2.some⟩
  constructor
  · rintro rfl
    let j : r.rep ≅ (Rig.unit R b.bump B).rep := k.one.some
    exact ⟨_, r.lsm_ap _ j.hom⟩
  · intro s
    exact ⟨biproduct.mapIso (fun _ : Fin n => (Pi.isoApp r.iso s).symm) ≪≫ (k.power s).some⟩

end BSD.P4.Double.CoverM.Play

namespace BSD.P4.Double.CoverM.Play

/-!
## Unary estimates
-/

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short Germ

variable {R : Realization} [R.World] {N : Model R}
variable {α : Type} {b : Budget α}

section
variable {B : α → AxBlock ℝ Unit} {x y : OTb b Unit} {s : Cut (Ctrl b.u ℝ)}

lemma advance {w} (d : Direct N.catalog b B w) (h : Advance x y s) (e : d.cost ≤ x.width ()) :
    Layer (d.wire x) (d.wire y) (d.pin y s)
      (h.up R B w) (Germ.read R B w y s) := by
  obtain ⟨f,g⟩ := (ShelfSpot.bar_cut h.add).stripe.rig_split (d.hot e) d.slot (d.pinSlot s)
  have g : (d.wire y).LSE (d.pin y s) (Germ.read R B w y s) := g
  have := g.split
  exact ⟨⟨h.exact R B w,inferInstance,inferInstance⟩,f,g⟩

lemma critical {a : α → ℝ} (h : ∀ i, x.width () i + Real.exp (a i) = s.val i) :
    IsIso (Germ.read R B (fun i => .ins plus () (a i)) x s) := by
  have m := read_mono (w := fun i => .ins plus () (a i)) (x:=x) (t:=s) R B
    (by intro i; simp [h])
  have e := read_epi (w := fun i => .ins plus () (a i)) (x:=x) (t:=s) R B
    (by intro i; simp [h])
  exact isIso_of_mono_of_epi _

lemma scalar {a : α → ℝ} (d : Direct N.catalog b B (fun i => .ins plus () (a i)))
    (hp : Bound.Poly b.u (fun i => s.val i / Real.exp (a i))) :
    Nonempty ((d.pin x s).rep ≅
      (Γ (QSlot (N.X b B (fun _ => 1)) [iarch () s])).obj x) := by
  have hv : N.Valid b B (fun i => .ins plus () (a i)) := d.ok
  have out := Station.Ports.bettiOut (S:=N.station b B) plus () a s hv (fun _ => hp)
  have back := Station.Ports.bettiIn (S:=N.station b B) plus () a s hv (fun _ => hp)
  have e := out.isIso back (by simp [smul_smul]) (by simp [smul_smul])
  let c := (Gate.arch () s).cuts (.ord b Unit)
  have cuts : c = [iarch () s] := by rw [iarch_eq,archMark_eq]; rfl
  change Nonempty (((Γ (QSlot (N.X b B _) [iarch () s])).obj x) ≅ _)
  rw [← cuts]
  exact ⟨(asIso (Γmap ((N.station b B).eval0 c
    (fun i => (WAtom.bettiOut (.ins plus () (a i)) () (s.atIndex i)).op)))).app x⟩
end

lemma stamp {B : α × ℕ → AxBlock ℝ Unit} {x : OTb b.bump Unit}
    {s : Cut (Ctrl b.bump.u ℝ)} {a : α × ℕ → ℝ}
    (allow : ∀ i, N.Allows (B i))
    (d : Direct N.catalog b.bump B (fun i => .ins plus () (a i)))
    (hp : Bound.Poly b.bump.u (fun i => s.val i / Real.exp (a i)))
    {n : ℕ} (h : ∀ i, (n : ℝ) * s.val i = R.b) :
    Stamp n (d.pin x s) :=
  Stamp.marker n h ⟨(scalar d hp).some ≪≫ (sections Unit _).mapIso
    ((QSlot.mapIso _ (N.catalog.scalar _ allow)).symm.app x)⟩

end BSD.P4.Double.CoverM.Play

end OAI.NumberTheory.BirchSwinnertonDyer
