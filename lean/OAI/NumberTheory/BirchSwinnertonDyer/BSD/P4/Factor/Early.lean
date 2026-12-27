module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Glare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R} (C : Catalog R M n) (j : Job R M n b I S)
    {D E : OTb b I} {s t : Span b.u}

private lemma pi_cart {J : Type*} {P : J → Type*} [∀ i, Category* (P i)]
    {A B C D : ∀ i, P i}
    {f : A ⟶ B} {g : A ⟶ C} {r : B ⟶ D} {s : C ⟶ D}
    (h : ∀ i, IsPullback (f i) (g i) (r i) (s i)) :
    IsPullback f g r s := by
  refine .mk' (funext fun i => (h i).w)
    (fun _ _ _ a b => funext fun i => (h i).hom_ext (congrFun a i) (congrFun b i))
    (fun _ x y e => ⟨fun i => (h i).lift (x i) (y i) (congrFun e i),
      funext fun i => IsPullback.lift_fst .., funext fun i => IsPullback.lift_snd ..⟩)

namespace Job

lemma Wide.split_inc {j : Job R M n b I S} (d : j.Wide D) (l : D ≤ E) :
    IsSplitMono (j.p.hop (wi l)) := by
  rw [← j.wire_hop l]
  choose r e using fun k => (show ∃ y, rise R j.B j.P .nil l k ≫ y = 𝟙 _ from
    let ⟨⟨y⟩⟩ := d.lit.split_rise l k
    ⟨_, y.id⟩)
  exact IsSplitMono.mk' ⟨r,funext e⟩

lemma Wide.pq_mono {j : Job R M n b I S} (d : j.Wide D) (l : D ≤ E) :
    Mono (j.pq.hop (wi l)) :=
  let _ := d.split_inc l
  inferInstanceAs (Mono ((S.mist b j.B).map (j.p.hop (wi l))))

lemma p_cart (x : I) (p q : Cut (Ctrl b.u Pole)) (a : apart p.val q.val)
    {A B K Z : OTb b I}
    (ab : A + (unaryCut x p).val = B)
    (ac : A + (unaryCut x q).val = K)
    (bz : B + (unaryCut x q).val = Z)
    (f : A ≤ B) (g : A ≤ K) (r : B ≤ Z) (t : K ≤ Z) :
    IsPullback (j.p.hop (wi f)) (j.p.hop (wi g)) (j.p.hop (wi r)) (j.p.hop (wi t)) := by
  rw [← j.wire_hop f, ← j.wire_hop g, ← j.wire_hop r, ← j.wire_hop t]
  exact pi_cart (fun k => pullback_Γ ((j.sheen k).cr x a) ab ac bz
    (homOfLE f) (homOfLE g) (homOfLE r) (homOfLE t))

section
variable (v w : Place ℚ)

def peg : Cut (Ctrl b.u Pole) :=
  ⟨heftPole b.u v j.H.val, map_nonneg _ j.H.2⟩

abbrev pegTw : Cut (OTb b I) := unaryCut j.x (j.peg v)

abbrev pegUp (D : OTb b I) := D + (j.pegTw v).val

omit [Finite I] [LinearOrder I] in
lemma peg_apart (h : v ≠ w) : apart (j.peg v).val (j.peg w).val :=
  fun i => RefinesPole.apart_pinCut Pole h ⟨_, j.H.2 i⟩ ⟨_, j.H.2 i⟩

variable {j}

lemma Early.above (d : j.Early D) : j.Wide (j.pegUp v D) := by
  refine d.ok.wideWith.change ?_ ?_
  · intro i _ k _
    simp [pegUp, pegTw, unaryCut, up, π, iarch_eq]
  · intro i _
    simp [pegUp, pegTw, unaryCut, peg, up, π, iarch_eq, Twist.width_unary, width_heft, mass_heftPole]

omit [Finite I] [LinearOrder I] in
lemma le_pegUp : D ≤ j.pegUp v D :=
  le_add_of_nonneg_right (j.pegTw v).2

lemma Early.pegs (d : j.Early D) :
    ∃ X Y Z, ∃ l : D ≤ X, ∃ m : D ≤ Y, ∃ n : X ≤ Z, ∃ k : Y ≤ Z,
      j.Wide X ∧ j.Wide Y ∧ j.Wide Z ∧
      IsPullback (j.pq.hop (wi (j.up_mono l))) (j.pq.hop (wi (j.up_mono m)))
        (j.pq.hop (wi (j.up_mono n))) (j.pq.hop (wi (j.up_mono k))) := by
  let v : Place ℚ := .finite (ratPlace ⟨2, Nat.prime_two⟩)
  let w : Place ℚ := .finite (ratPlace ⟨3, Nat.prime_three⟩)
  have h : v ≠ w := by
    simp [v,w]
    change (⟨2, Nat.prime_two⟩ : Nat.Primes) ≠ ⟨3, Nat.prime_three⟩
    decide
  have x : D ≤ j.pegUp v D := le_pegUp v
  have y : D ≤ j.pegUp w D := le_pegUp w
  have z : j.pegUp v D ≤ j.pegUp w (j.pegUp v D) := le_pegUp w
  have k : j.pegUp w D ≤ j.pegUp w (j.pegUp v D) := add_le_add_left x _
  exact ⟨_, _, _, x, y, z, k,
    d.above v, d.above w, (d.above v).early.above w,
    (j.p_cart j.x _ _ (j.peg_apart v w h)
      (add_right_comm ..) (add_right_comm ..) (add_right_comm ..)
      (j.up_mono x) (j.up_mono y) (j.up_mono z) (j.up_mono k)).map (S.mist b j.B)⟩

end
end Job

namespace Wing
variable {j} {v : Sail j} (u : Wing v)

def Fence (z : v.wq (wire D) ⟶ j.pq (wire (j.up D))) : Prop :=
  ∀ {X} (h : j.Wide X) (l : D ≤ X),
    z ≫ j.pq.hop (wi (j.up_mono l)) = v.wq.hop (wi l) ≫ u.g h

variable {u}

lemma fence_of {z} (h : j.Wide E) (l : D ≤ E)
    (e : z ≫ j.pq.hop (wi (j.up_mono l)) = v.wq.hop (wi l) ≫ u.g h) :
    u.Fence z := by
  intro X hx m
  obtain ⟨Z,a,hz⟩ := (X + (E - D)).exists_ge_wideWith j.margin
  have b : X ≤ Z := (le_add_of_nonneg_right (sub_nonneg.mpr l)).trans a
  have c : E ≤ Z := by
    rw [add_comm, sub_add_eq_add_sub, add_sub_assoc] at a
    exact (le_add_of_nonneg_right (sub_nonneg.mpr m)).trans a
  have := hx.shift.pq_mono (j.up_mono b)
  rw [← cancel_mono (j.pq.hop (wi (j.up_mono b))), Category.assoc, Category.assoc,
    ← u.nat_g hx hz b, Trail.hop_hop_assoc, Trail.hop_hop,
    ← v.wq.hop_hop_assoc (wi l) (wi c), u.nat_g h hz c,
    ← Category.assoc, ← e, Category.assoc, Trail.hop_hop]

variable (u)

lemma exists_fence (d : j.Early D) : ∃ z, u.Fence (D := D) z := by
  obtain ⟨_,_,_,l,m,n,k,x,y,z,H⟩ := d.pegs
  refine ⟨H.lift (v.wq.hop (wi l) ≫ u.g x) (v.wq.hop (wi m) ≫ u.g y) ?_,
    fence_of x l (IsPullback.lift_fst ..)⟩
  rw [Category.assoc, Category.assoc, ← u.nat_g x z n, ← u.nat_g y z k,
    Trail.hop_hop_assoc, Trail.hop_hop_assoc]

def back (d : j.Early D) : v.wq (wire D) ⟶ j.pq (wire (j.up D)) :=
  (u.exists_fence d).choose

lemma fence (d : j.Early D) : u.Fence (u.back d) :=
  (u.exists_fence d).choose_spec

lemma back_eq (d : j.Wide D) : u.back d.early = u.g d := by simpa using u.fence d.early d le_rfl

@[reassoc]
lemma nat_back (d : j.Early D) (e : j.Early E) (l : D ≤ E) :
    v.wq.hop (wi l) ≫ u.back e = u.back d ≫ j.pq.hop (wi (j.up_mono l)) := by
  obtain ⟨X,m,h⟩ := E.exists_ge_wideWith j.margin
  have := e.ok.pq_mono (j.up_mono m)
  rw [← cancel_mono (j.pq.hop (wi (j.up_mono m))),Category.assoc,Category.assoc,
    u.fence e h m, Trail.hop_hop_assoc,Trail.hop_hop,u.fence d h (l.trans m)]

end Wing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
