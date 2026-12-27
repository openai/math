module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Beacon

/-!
# Isomorphism testing by probes with added pins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P2 QSlot
open scoped ENNReal NNReal

variable {I : Type} {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [HasOrdinary P]

local notation "T" => Twist I P Seam

variable [Finite I] [LinearOrder I]
variable [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
variable {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]

attribute [local instance] Abelian.hasFiniteBiproducts


variable {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {c : ℝ} (S : Sounder X Q c)

open RefinesPole

def Peg (v : Place ℚ) (i : I) (p : Cut T) : Prop :=
  ∃ w, p = unaryCut i (pinCut P v w)

lemma Peg.gate {I : Type} {P : Type*} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {v} {i} {p : Cut (Twist I P Seam)} : Peg v i p → Gate Twist.rectangleHom i p
  | ⟨_,e⟩ => ⟨_,e⟩


lemma exists_peg {I : Type} {P : Type*} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    (v : Place ℚ) (i : I) (b c : I → ℝ) :
    ∃ p : Cut (Twist I P Seam), Peg v i p ∧ Toll Twist.rectangleHom Set.univ b i p ∧
      Toll Twist.rectangleHom Set.univ c i p := by
  let w : ℝ≥0 := (max (b i) (c i)).toNNReal
  have h : max (b i) (c i) ≤ (w : ℝ) := le_max_left _ _
  exact ⟨unaryCut i (pinCut P v w), ⟨w,rfl⟩,
    ⟨trivial,_,rfl, by rw [mass_pinCut]; exact (max_le_iff.mp h).1⟩,
    ⟨trivial,_,rfl, by rw [mass_pinCut]; exact (max_le_iff.mp h).2⟩⟩

private lemma patch {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {a b c d a' b' c' d' : A} {f : a ⟶ b} {g : a ⟶ c} {h : b ⟶ d} {k : c ⟶ d}
    {f' : a' ⟶ b'} {g' : a' ⟶ c'} {h' : b' ⟶ d'} {k' : c' ⟶ d'}
    (p : IsPullback f g h k) (p' : IsPullback f' g' h' k')
    {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {w : d ⟶ d'}
    (e : f ≫ y = x ≫ f') (e' : g ≫ z = x ≫ g')
    (u : h ≫ w = y ≫ h') (u' : k ≫ w = z ≫ k')
    (iy : IsIso y) (iz : IsIso z) (iw : IsIso w) : IsIso x := by
  have eq : (f' ≫ inv y) ≫ h = (g' ≫ inv z) ≫ k := by
    rw [← cancel_mono w]
    simp [u,u',p'.w]
  refine ⟨p.lift _ _ eq, p.hom_ext ?_ ?_, p'.hom_ext ?_ ?_⟩
  all_goals simp
  · rw [← Category.assoc, ← e]; simp
  · rw [← Category.assoc, ← e']; simp
  · rw [← e, p.lift_fst_assoc]; simp
  · rw [← e', p.lift_snd_assoc]; simp

private lemma finish {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {a b c d : A} {f : a ⟶ b} {g : c ⟶ d}
    {x : a ⟶ c} {y : b ⟶ d} (eq : f ≫ y = x ≫ g)
    (m : Mono f) (h : IsIso y) : Mono x := by
  have : Mono (x ≫ g) := by rw [←eq]; infer_instance
  exact mono_of_mono x g

variable {vs ws : List I} {ps : List (Cut (Twist I P Seam))}
variable {d x y : Twist I P Seam}
variable (f : Sat (QSlot X ps) (QSlot X ps) d) (h : x + d ≤ y)

abbrev sight (Q : C ⥤ A) {qs} (r : Restr X ps qs) :=
  Q.map ((f.descend r r).Γ.app x y h)

private lemma turn {I : Type} {P : Type*} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [HasOrdinary P] [Finite I] [LinearOrder I]
    [Apart P] [Mass P ℝ] [Controls P] [RefinesPole P]
    {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A] [LengthInf A]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (Twist I P Seam) C} {Q : C ⥤ A} {ps : List (Cut (Twist I P Seam))}
    {d x y : Twist I P Seam} (f : Sat (QSlot X ps) (QSlot X ps) d) (h : x + d ≤ y)
    {qs qs'} (r : Restr X ps qs) (r' : Restr X ps qs')
    (sub : qs ⊆ qs') :
    Q.map (gridRes X x qs qs' sub) ≫ sight f h Q r' =
    sight f h Q r ≫ Q.map (gridRes X y qs qs' sub) := by
  have z : Restr X qs qs' := fun p hp => Restr.refl X qs' p (sub hp)
  unfold sight gridRes
  rw [← f.descend_descend r r z z, ← Q.map_comp, ← Q.map_comp]
  exact congrArg Q.map (by
    rw [Sat.Γ_app,Sat.Γ_app]
    have a := congrArg (sections I C).map ((f.descend r r).res_descend z z x y h)
    rw [Functor.map_comp,Functor.map_comp] at a
    exact a)

variable [PreservesFiniteLimits Q]

lemma repair (B : S.Beacon) (v : Place ℚ) (gp : Gates Twist.rectangleHom vs ps)
    (n : vs.Nodup) (width : ∀ i, i ∉ vs → x.width i = y.width i)
    (full : ∀ {gs ws}, List.Forall₂ (Peg v) ws gs → (ws++vs).Nodup →
      (∀ i, i ∈ ws++vs) → Mono (sight f h Q (Grid.append X ps gs))) :
    IsIso (Q.map (f.Γ.app x y h)) := by
  suffices aux : ∀ {gs ws}, List.Forall₂ (Peg v) ws gs → (ws++vs).Nodup →
      IsIso (sight f h Q (Grid.append X ps gs)) by
    have e := aux .nil n
    unfold sight at e
    simpa [Sat.descend_self] using e

  obtain ⟨a,ha⟩ := x.seam.exists_fits
  obtain ⟨b,hb⟩ := y.seam.exists_fits
  have peg := fun i => exists_peg (P := P) v i (a+0+x.width) (b+0+y.width)
  intro gs ws
  let := Fintype.ofFinite I
  induction ws using (measure (fun ws => Fintype.card I - (ws++vs).length)).wf.induction generalizing gs with
  | h ws ih =>
  intro pg ng
  have rest {gs' ws'} (p : List.Forall₂ (Peg v) ws' gs') (n : (ws'++vs).Nodup)
      (lt : ws.length < ws'.length) :
      IsIso (sight f h Q (Grid.append X ps gs')) := by
    refine ih _ ?_ p n
    have := n.length_le_card
    change _ - (ws'++vs).length < _ - (ws++vs).length
    simp only [List.length_append] at *
    omega
  have g : Gates Twist.rectangleHom (ws++vs) (gs++ps) :=
    List.rel_append (List.Forall₂.imp (fun _ _ => Peg.gate) pg) gp
  by_cases one : Set.Subsingleton {i | i ∉ ws++vs}
  · have r := S.regular_gates g ng
    have len := B.still g ng one x y (fun i hi => width i (fun h => hi (List.mem_append_right _ h)))
    unfold read at len
    rw [Gauge.len_read,Gauge.len_read] at len
    suffices m : Mono (sight f h Q (Grid.append X ps gs)) from
      isIso_of_mono_of_elen_le _
        ((ENNReal.toReal_le_toReal (S.gauge _ r y) (S.gauge _ r x)).mp len.symm.le)
        (S.gauge _ r x)
    by_cases all : ∀ i, i ∈ ws++vs
    · exact full pg ng all
    obtain ⟨i,hi⟩ := not_forall.mp all
    obtain ⟨p,hp,tp,-⟩ := peg i
    have ni := List.nodup_cons.mpr ⟨hi,ng⟩
    have := S.frame.gates_detect S.sheaf g ha (.cons tp .nil) ni
    exact finish (turn f h _ (Grid.append X ps (p::gs)) (by simp))
      (@Functor.map_mono _ _ _ _ Q _ _ _ _ this) (rest (.cons hp pg) ni (by simp))
  obtain ⟨i,hi,j,hj,ne⟩ := Set.not_subsingleton_iff.mp one
  obtain ⟨p,hp,tx,ty⟩ := peg i
  obtain ⟨q,hq,ux,uy⟩ := peg j
  have ni := List.nodup_cons.mpr ⟨hi,ng⟩
  have nj := List.nodup_cons.mpr ⟨hj,ng⟩
  have nij : (i::j::(ws++vs)).Nodup := List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim ne hi,nj⟩
  have r := S.regular_gates (.cons hp.gate (.cons hq.gate g)) nij
  have Xp := ((g.lowerBand S.frame.freePoles (S.frame.toInertia.lowerBand ha)
    (by simp)).pullback tx ux nij r).map Q
  have Yp := ((g.lowerBand S.frame.freePoles (S.frame.toInertia.lowerBand hb)
    (by simp)).pullback ty uy nij r).map Q
  exact patch Xp Yp
    (turn f h _ (Grid.append X ps (p::gs)) _) (turn f h _ (Grid.append X ps (q::gs)) _)
    (turn f h _ (Grid.append X ps (p::q::gs)) _) (turn f h _ _ _)
    (rest (.cons hp pg) ni (by simp))
    (rest (.cons hq pg) nj (by simp))
    (rest (.cons hp (.cons hq pg)) nij (by simp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Sounder
