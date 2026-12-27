module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family

/-!
# Geometric input for edge symbols
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Common BSD.Plate

namespace BSD.P6.Esis.Garden

open scoped BSD.Common.Analytic
open Edge Polar

variable {D t : ℕ} [Tall D]

/-- An affine-linear combination on fibers. -/
def rowOp (v : Fin t → ℤ) (P : Tile D) : vine D t ⟶ vine D 1 :=
  linear (fun _ => v) (fun _ => P)

lemma rowOp_ch (v : Fin t → ℤ) (P : Tile D) (r) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    (rowOp v P).hom.app r (ch r M z x) =
      ch r M z (fun _ => (∑ j, v j • x j) + spot M P) :=
  linear_ch _ _ _ _ hz x

lemma rowOp_book (v : Fin t → ℤ) (P : Tile D) (r) (M) {q : Plane t} (hq : 0 < q.1.im) :
    (rowOp v P).hom.app r ((book D t r).ch M q) =
      ch r M q.1 (fun _ => tracePt v P M q) := by
  rw [book_ch]
  exact rowOp_ch _ _ _ _ hq _

lemma axis_double (k) : axis D k + axis D k ≠ 0 := by
  intro h
  have e : ((2 : ℕ) : ZMod D) = 0 := by
    simpa [← one_add_one_eq_two] using congrFun h k
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff ..).mp e)
  have := Tall.min D
  omega

def family (D t : ℕ) [Tall D] : Family (vine D t) (book D t here) where
  dim := dim_vine ..
  transforms C P := by
    refine ⟨linear C P,fun M z x y hz e => ?_⟩
    rw [book_ch,book_ch,funext e]
    exact linear_ch _ _ _ _ hz _
  W k := W (axis D k)
  frame k := frame_W (axis_double k)
  alg k v P U f h := by
    have r (y) (M) {q : Plane t} (hq : 0 < q.1.im)
        (e : f.pt here y = (book D t here).ch M q) :
        (f ≫ rowOp v P).hom.app here y =
          ch here M q.1 (fun _ => tracePt v P M q) :=
      (congrArg ((rowOp v P).hom.app here) e).trans (rowOp_book _ _ _ _ hq)
    obtain ⟨u,hu⟩ := alg_W (axis_double k) here (f ≫ rowOp v P) (fun y => by
      obtain ⟨M,q,hq,e⟩ := (book D t here).onto (f.pt here y)
      exact ⟨M,_,_,hq,h y M q hq e.symm,r y M hq e.symm⟩)
    exact ⟨u.hom,fun y M q hq e =>
      hu y M _ _ hq (ord_eq_zero.mp (h y M q hq e)).1 (r y M hq e)⟩


lemma spin_ch (g : Swirl D t) (r : ℚ →+* ℂ) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    ((family D t).spin g).hom.app r (ch r M z x) = ch r M z (g.apply M x) := by
  obtain rfl : r = here := Subsingleton.elim ..
  obtain ⟨x,rfl⟩ := positions_surjective x
  obtain ⟨y,e⟩ := positions_surjective (g.apply M (positions x))
  rw [← book_ch _ _ (z,x),← e,← book_ch _ _ (z,y)]
  exact (family D t).spin_ch g M hz e

lemma turn_ch (s : Signed t) (r : ℚ →+* ℂ) (M) {z : ℂ} (hz : 0 < z.im) (x) :
    ((family D t).turn s).hom.app r (ch r M z x) = ch r M z (s.on x) := by
  rw [Edge.Family.turn,spin_ch _ _ _ hz]
  exact congrArg _ (funext fun i => by simp [Swirl.apply])

lemma spin_foot (g : Swirl D t) :
    (family D t).spin g ≫ foot D t = foot D t :=
  ext_ch here fun M z hz x => by
    rw [QP.comp_hom,Sch.comp_app,spin_ch _ _ _ hz,foot_ch _ _ hz,foot_ch _ _ hz]

lemma turn_foot (s : Signed t) :
    (family D t).turn s ≫ foot D t = foot D t :=
  spin_foot _

/-! Projection dropping the last coordinate. -/

def pr (D t : ℕ) [Tall D] : vine D (t+1) ⟶ vine D t :=
  linear (fun i j => if i.castSucc = j then 1 else 0) 0

lemma pr_ch (r) (M : Label D) {z : ℂ} (hz : 0 < z.im) (x) :
    (pr D t).hom.app r (ch r M z x) = ch r M z (Fin.init x) := by
  rw [pr,linear_ch _ _ _ _ hz]
  exact congrArg _ (funext fun i => by simp [ite_smul,Fin.init])

lemma pr_foot (D t : ℕ) [Tall D] :
    pr D t ≫ foot D t = foot D (t+1) :=
  linear_foot ..

def mirror (D t : ℕ) [Tall D] : vine D (t+1) ⟶ vine D (t+1) :=
  (family D (t+1)).turn (Signed.flip (Fin.last t))

lemma mirror_ch (r) (M : Label D) {z : ℂ} (hz : 0 < z.im) (x) :
    (mirror D t).hom.app r (ch r M z x) =
      ch r M z (Fin.snoc (Fin.init x) (-x (Fin.last t))) := by
  rw [mirror,turn_ch _ _ _ hz]
  refine congrArg _ (funext (Fin.lastCases ?_ (fun i => ?_))) <;>
    simp [Signed.on_apply,Fin.init]

lemma mirror_pr (D t : ℕ) [Tall D] :
    mirror D t ≫ pr D t = pr D t :=
  ext_ch here fun M z hz x => by
    rw [QP.comp_hom,Sch.comp_app,mirror_ch _ _ hz,pr_ch _ _ hz,pr_ch _ _ hz,Fin.init_snoc]

lemma mirror_squared (D t : ℕ) [Tall D] :
    mirror D t ≫ mirror D t = 𝟙 _ :=
  ext_ch here fun M z hz x => by
    rw [QP.comp_hom,Sch.comp_app,mirror_ch _ _ hz,mirror_ch _ _ hz,
      Fin.init_snoc,Fin.snoc_last,neg_neg,Fin.snoc_init_self]
    rfl

lemma proper_pr (D t : ℕ) [Tall D] (r : ℚ →+* ℂ) : IsProperMap ((pr D t).hom.app r) := by
  have := ((vine D t).scene r).t2
  refine isProperMap_of_comp_of_t2 ((pr D t).hom.continuous_app _)
    ((foot D t).hom.continuous_app _) ?_
  change IsProperMap ((pr D t ≫ foot D t).hom.app r)
  rw [pr_foot]
  exact proper_foot ..

lemma pr_flip (i : Fin t) :
    (family D (t+1)).turn (Signed.flip i.castSucc) ≫ pr D t =
      pr D t ≫ (family D t).turn (Signed.flip i) :=
  ext_ch here fun M z hz x => by
    rw [QP.comp_hom,QP.comp_hom,Sch.comp_app,Sch.comp_app,
      turn_ch _ _ _ hz,pr_ch _ _ hz,pr_ch _ _ hz,turn_ch _ _ _ hz]
    exact congrArg _ (funext fun j => by simp [Signed.on_apply,Fin.init])

end BSD.P6.Esis.Garden

end OAI.NumberTheory.BirchSwinnertonDyer
