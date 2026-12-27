module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery.Arcs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.StationEval

/-!
# Station readings at a full seat

We assemble several compatibilities of low cochains, arc values
and wiring, used throughout the recovery proofs. Orientation as
in `Stars.Low` and `Recovery.Arcs`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery

open Raw Stars P2 P4 _root_.CategoryTheory CategoryTheory Limits SharedCat FM

structure Post (n : Node) where
  station : Raw.Station n
  full : station.seat.full = true

variable {n n' : Node} {C : Context} {D E : Sheet C} {B : Block C} {F : Level}
    {i j : B.J} {w : Window}

namespace Post

variable (P : Post n)

abbrev X := P.station.force P.full
abbrev A := P.X.A

abbrev K (D : Sheet C) (B : Block C) := P.X.complex D B.J

abbrev At (D : Sheet C) (a : Wheel C n) := Pro.const.obj ((D.V a).obj P.A)

/-! ## Vertex and side values -/

variable {a b : Wheel C n}

def tooth (D : Sheet C) (i : B.J) : (P.K D B).X 0 ⟶ P.At D (B.vertex i) :=
  (P.X.limit D).singleVert i _

def flank (D : Sheet C) (a : Wheel C n) (i j : B.J) (hi : i.val ∈ a.val.face)
    (hj : j.val ∈ a.val.face) :
    (P.K D B).X 1 ⟶ P.At D a :=
  (P.X.limit D).side a i j hi hj

def vert (i : B.J) : El ((P.K D B).X 0) →ₗ[R (Book C)] Val D (B.vertex (n:=n) i) P.A :=
  ap (P.tooth D i)

def side (a : Wheel C n) (i j : B.J) (hi : i.val ∈ a.val.face)
    (hj : j.val ∈ a.val.face) :
    El ((P.K D B).X 1) →ₗ[R (Book C)] Val D a P.A :=
  ap (P.flank D a i j hi hj)

def transmit (h : a ≤ b) : Val D a P.A →ₗ[R (Book C)] Val D b P.A :=
  pap ((P.X.system D).map (homOfLE h))

lemma transmit_fixed (h : a ≤ b) (root : a.val.root = b.val.root) :
    P.transmit (D:=D) h = step h := by
  unfold transmit X
  rw [P.station.system_map_root P.full _ _ _ _ root]
  rfl

lemma side_transmit (h : a ≤ b) (i j : B.J) (hi hj) (x : El ((P.K D B).X 1)) :
    P.transmit h (P.side a i j hi hj x) = P.side b i j (h.1 hi) (h.1 hj) x :=
  (ap_comp ..).symm.trans (ap_congr ((P.X.limit D).side_map (homOfLE h) i j hi hj) x)

lemma side_swap (a : Wheel C n) (i j : B.J) (hi hj) (x : El ((P.K D B).X 1)) :
    P.side a i j hi hj x = -P.side a j i hj hi x :=
  (ap_congr ((P.X.limit D).side_swap ..) x).trans (ap_neg ..)

lemma vert_ext {x y : El ((P.K D B).X 0)} (e : ∀ i : B.J, P.vert i x = P.vert i y) :
    x = y :=
  (P.X.limit D).singleVert_ext (B.vertex_ok) e

lemma exists_vert (x : ∀ i : B.J, Val D (B.vertex (n:=n) i) P.A) :
    ∃ y, ∀ i, P.vert i y = x i :=
  (P.X.limit D).exists_singleVert B.vertex_ok x

lemma side_d (i j : B.J) (hi : B.vertex i ≤ a) (hj : B.vertex j ≤ a)
    (x : El ((P.K D B).X 0)) :
    P.side a i j (hi.1 (Finset.mem_singleton_self _)) (hj.1 (Finset.mem_singleton_self _))
      (ap ((P.K D B).d 0 1) x) =
      P.transmit hj (P.vert j x) - P.transmit hi (P.vert i x) := by
  unfold side flank
  erw [← ap_comp, FaceLimit.d_side, ap_sub,
    FaceLimit.vert_eq _ _ _ _ (B.vertex_ok j),
    FaceLimit.vert_eq _ _ _ _ (B.vertex_ok i)]
  exact congrArg₂ _ (ap_comp ..) (ap_comp ..)

def edge (see : Sees n F) (i j : B.J) (γ : F.G) (s : Short n w) :=
  P.side (D:=D) (B.arc i j see γ s) i j (by exact Finset.mem_insert_self ..)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

def readings (see : Sees n F) (x : El ((P.K D B).X 1)) :
    Readings B D P.A see :=
  fun i j γ _ s => P.edge see i j γ s x

/-- Transport from j to i when the relative colour (j/i) is γ. -/
def Mark (ρ : F.G → (P.A ⟶ P.A)) :=
  ∀ (s : Finset ℝ) (j i : ℝ), j ∈ s → i ∈ s → ∀ p,
    (Route.refl P.X).turn s j i p = ρ (F.res (p j * (p i)⁻¹))

variable {P} {ρ : F.G → (P.A ⟶ P.A)}

lemma Mark.receive (mark : P.Mark ρ) (h : a ≤ b) (γ : F.G)
    (color : ∀ p, Good b.val p → F.res (p a.val.root * (p b.val.root)⁻¹) = γ)
    (x : Val D a P.A) :
    P.transmit h x = coeff (ρ γ) (step h x) := by
  have ja := h.1 a.val.root_mem
  have ib := b.val.root_mem
  have turn : D.act b ((Route.refl P.station).turn b.val.face a.val.root b.val.root) =
      (D.V b).map (ρ γ) := by
    refine (D.act_ext b ((Route.refl P.station).label_turn ja ib)
      (.const (ρ γ)) (fun p hp => ?_)).trans (D.act_const ..)
    exact (mark _ _ _ ja ib p).trans (congrArg _ (color p hp))
  unfold transmit X
  rw [P.station.system_map, turn, pap_comp]
  rfl

lemma Mark.edge_d (mark : P.Mark ρ) (ij : i ≠ j)
    (see : Sees n F) (γ : F.G) (s : Short n w) (x) :
    P.edge see i j γ s (ap ((P.K D B).d 0 1) x) =
      coeff (ρ γ) (step (tip ij) (P.vert j x)) - step (toe see j γ s) (P.vert i x) := by
  rw [edge,P.side_d i j (toe see j γ s) (tip ij)]
  rw [mark.receive (tip ij) γ (fun _ => good_single (different ij)),
    P.transmit_fixed (toe ..) rfl]

lemma Mark.accord (mark : P.Mark ρ) (see : Sees n F) {x}
    (hx : IsCycle (P.K D B) 1 x) : Accord ρ (P.readings see x) where
  trim := by
    intro _ _ i j _ γ _ _ h
    rw [← P.transmit_fixed (trim h) rfl]
    exact P.side_transmit ..
  reverse ij e := by
    rw [← mark.receive e _ (fun _ => good_single (different ij))]
    unfold readings edge
    rw [P.side_transmit]
    exact P.side_swap ..
  triangle {i j k γ _ _ _ _ _ _ _ _ a} ij _ _ root l r t := by
    have color : ∀ p, Good a.val p → F.res (p j * (p a.val.root)⁻¹) = γ := by
      intro p hp
      rw [root]
      exact good_single (different ij) (hp.of_le l)
    rw [← mark.receive t γ color, ← P.transmit_fixed r root.symm,
      ← P.transmit_fixed l root.symm]
    unfold readings edge
    rw [P.side_transmit, P.side_transmit, P.side_transmit]
    exact ((P.X.limit D).side_cycle hx ..).symm

variable (P)

/-! ## Change of post -/

variable (Q : Post n')

private lemma route_preserves (B : Block C) (r : Route P.X Q.X) (D : Sheet C) (a : Wheel C n) :
    (P.X.limit D).Preserves (Q.X.limit D) a (a.up r.change.le)
      (r.complexMap D B.J) (Pro.const.map ((r.systemMap D).app a)) :=
  (P.X.limit D).preserves_map _ _ _ (r.faceMap D) _
    (fun s ha _ => r.faceMap_proj D s a ha)

private lemma route_entry (r : Route P.X Q.X) (hr : r.Matched) (x : Val D a P.A) :
    ap (Pro.const.map ((r.systemMap D).app a)) x =
      coeff r.ab (send r.change.le x) := by
  have f := hr.systemMap_app rfl rfl D a
  change ((r.systemMap D).app a) = _ at f
  rw [f,ap_const,pap_comp]
  rfl

lemma vert_route (r : Route P.X Q.X) (hr : r.Matched)
    (i : B.J) (x : El ((P.K D B).X 0)) :
    Q.vert i (ap ((r.complexMap D B.J).f 0) x) =
      coeff r.ab (send r.change.le (P.vert i x)) :=
  (ap_comp ..).symm.trans ((ap_congr ((P.route_preserves Q B r D (B.vertex i)).vert i
    (by exact Finset.mem_singleton_self _) (Finset.mem_singleton_self _)) x).trans
    ((ap_comp ..).trans (P.route_entry Q r hr _)))

lemma side_route (r : Route P.X Q.X) (hr : r.Matched)
    (a : Wheel C n) (i j : B.J) (hi hj) (x : El ((P.K D B).X 1)) :
    Q.side (a.up r.change.le) i j hi hj (ap ((r.complexMap D B.J).f 1) x) =
      coeff r.ab (send r.change.le (P.side a i j hi hj x)) :=
  (ap_comp ..).symm.trans ((ap_congr ((P.route_preserves Q B r D a).side i j hi hj hi hj) x).trans
    ((ap_comp ..).trans (P.route_entry Q r hr _)))

/-! ## Evaluating cochains -/

open FaceLimit

variable {N : ModuleCat ℤ}

private lemma leg_eval (a : Wheel C n) {k : ℕ} (s : Faces B.J)
    (h : s.val.card = k+1) (ha : s.val ⊆ a.val.face)
    (f : N ⟶ P.X.ambient.X k) (x : El (D.PW.obj N)) :
    ap ((P.X.limit D).leg k s a ha)
      (ap ((P.X.eval D B.J).f k) (ap (D.PW.map f) x)) =
    pap (D.emit a P.A (fun p => f ≫ P.X.listen a.val.face a.val.root
      (FaceRead.vertices s.val h) p)) x := by
  rw [← ap_comp ((P.X.eval D B.J).f k), leg]
  erw [P.X.eval_proj _ _ _ h, P.station.read_force P.full]
  erw [ap_const, ← pap_comp (D.W.map f)]
  erw [D.map_emit a f (P.station.label_listen a.val.root_mem
    (fun v => ha (FaceRead.mem _ _ v)))]
  rfl

lemma vert_eval (i : B.J) (f : N ⟶ P.X.ambient.X 0) (x : El (D.PW.obj N)) :
    P.vert i (ap ((P.X.eval D B.J).f 0) (ap (D.PW.map f) x)) =
    pap (D.emit (B.vertex i) P.A (fun p => f ≫ P.X.listen (j:=0) {i.val} i.val
      (fun _ => i.val) p)) x := by
  have h : (FaceLimit.tip i).val.card = 0+1 := by simp
  have e : FaceRead.vertices _ h = (fun _ => i.val) :=
    funext fun k => Finset.mem_singleton.mp (FaceRead.mem _ _ k)
  exact (P.leg_eval (B.vertex i) _ h le_rfl f x).trans (by rw [e]; rfl)

lemma side_emit (a : Wheel C n) (ji : j < i) (hi hj)
    (f : N ⟶ P.X.ambient.X 1) (x : El (D.PW.obj N)) :
    P.side a i j hi hj (ap ((P.X.eval D B.J).f 1) (ap (D.PW.map f) x)) =
    pap (D.emit a P.A
      (fun p => f ≫ P.X.listen (j:=1) a.val.face a.val.root ![i.val,j.val] p)) x := by
  rw [side,flank,side_of_gt _ _ ji]
  refine (P.leg_eval (k:=1) a _ (pair_card ji) _ f x).trans ?_
  erw [vertices_pair ji]

end Post
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Recovery
