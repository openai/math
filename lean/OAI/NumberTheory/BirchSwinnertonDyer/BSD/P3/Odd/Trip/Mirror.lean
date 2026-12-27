module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Square.Circuit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Couple.Sight.Yoke

/-!
# Cancellation in the return square
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P4 SharedCat QSlot _root_.CategoryTheory CategoryTheory Log Couple
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {T : Primary}
  {ℓ : Nat.Primes}
local notation "ρ" => xyRay ℓ


namespace Square

variable (R) in
abbrev Flight (q : Square) {i j k} (r : Passage i j k) :=
  r.start.page R q.toCouple ⟶ r.finish.page R q.toCouple

variable {q : Square} (t : q.Sight R ℓ)

/-! ## Two durations -/

namespace Proper
variable (h : Proper T q)
include h

lemma foyer_short :
    q.full.start.encode t ≫
      t.δ.map ((q.K R).map (crop R q.x q.p q.t' q.p q.t) (𝟙 _)) =
    q.quick.start.encode t := by
  rw [Port.encode,Category.assoc,← t.δ.map_comp,Port.printPage,← Kronecker.map_comp,
    Category.comp_id]
  have e : q.full.start.rd R q.x false ≫ crop R q.x q.p q.t' q.p q.t =
      q.quick.start.rd R q.x false :=
    Pane.read_crop _ (R.binary_sWire _) le_rfl (h.short.trans h.long)
      ((q.full.start.loads false).below _)
  rw [e]; rfl

lemma ledge_short :
    q.full.finish.encode t ≫
      t.δ.map ((q.K R).map (𝟙 _) (crop R q.y 0 q.u' 0 q.u)) =
    q.quick.finish.encode t := by
  rw [Port.encode,Category.assoc,← t.δ.map_comp,Port.printPage,← Kronecker.map_comp,
    Category.comp_id]
  have e : q.full.finish.rd R q.y true ≫ crop R q.y 0 q.u' 0 q.u =
      q.quick.finish.rd R q.y true :=
    Pane.read_crop _ (R.binary_sWire _) le_rfl h.longer
      ((q.full.finish.loads true).below _)
  rw [e]; rfl

omit h in
private lemma mediated {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {W X Y Z : C} (u : W ⟶ X) (v : X ⟶ Z) (r : W ⟶ Y) (s : Y ⟶ Z)
    {A B : D} (t : A ⟶ B)
    (a : A ⟶ G.obj W) (b : A ⟶ G.obj X)
    (c : B ⟶ G.obj Y) (d : B ⟶ G.obj Z)
    (e : Epi a)
    (i : a ≫ G.map u = b) (j : c ≫ G.map s = d)
    (k : b ≫ G.map v = t ≫ d) (l : a ≫ G.map r = t ≫ c) :
    G.map (u ≫ v) = G.map (r ≫ s) := by
  rw [← cancel_epi a,G.map_comp,G.map_comp,← Category.assoc,i,k,
    ← Category.assoc a,l,Category.assoc,j]

lemma shorten {f : q.Flight R q.quick} {F : q.Flight R q.full}
    (hf : Ticket h.quick_good f) (hF : Ticket h.full_good F) :
    (q.K R).map (crop R q.x q.p q.t' q.p q.t) (𝟙 _) ≫ f =
      F ≫ (q.K R).map (𝟙 _) (crop R q.y 0 q.u' 0 q.u) := by
  apply sight_ext
  intro ℓ t
  obtain ⟨z,j⟩ := h.full_good.journey t.S (𝟙 _)
  have f' := hf ℓ t (show Journey t.S h.quick_good (𝟙 _) z from j)
  have F' := hF ℓ t j
  rw [Category.id_comp] at f' F'
  exact mediated t.δ _ f F _ z
    (q.full.start.encode t) (q.quick.start.encode t)
    (q.full.finish.encode t) (q.quick.finish.encode t)
    (h.full_good.start.epi t) (h.foyer_short t) (h.ledge_short t) f' F'

end Proper

end Square

section
variable {i j : Bool} {p : Halt i} {q : Halt j}
  {f : Bill i j} (h : f.Good T p q)

include h

lemma Bill.Good.start_le (hq : q.Good) :
    ρ p.padded ≤ ρ (f.tally p q) :=
  (ρ).monotone' ((le_add_of_nonneg_right (add_nonneg h.charge hq.extra)).trans h.paid₀)

lemma Bill.Good.finish_le (hp : p.Good) :
    ρ q.padded ≤ ρ (f.tally p q) :=
  (ρ).monotone' (le_add_of_nonneg_right (h.paddedDen hp))
end

lemma xyGain {a b c} (h : a+b ≤ c) : ρ a + ρ b ≤ ρ c := by
  rw [← map_add]; exact (ρ).monotone' h

namespace Square
variable {q : Square}

lemma steppe_gain (q : Square) :
    ρ q.full.finish.halt.padded + ρ q.liftFee ≤ ρ q.inward.start.halt.padded :=
  xyGain q.steppe_padded.ge

namespace Proper
variable (h : Proper T q)
include h

lemma end_gain :
    ρ q.full.start.halt.padded + ρ q.liftFee ≤ ρ q.inward.finish.halt.padded :=
  xyGain h.gain_end

lemma reflect {S : Sense R ℓ Bool} {C : Obj S.P}
    {x : C ⟶ Deck S q.full.start.halt}
    {z : C ⟶ Deck S q.full.finish.halt}
    (M : Sat (S.X 1) (S.X 1) (ρ q.liftFee))
    (j : Journey S h.full_good x z) :
    Journey S h.inward_good (drift z M q.steppe_gain) (drift x M h.end_gain) := by
  obtain ⟨y,v,f₁,f₂,g⟩ := j
  have e : z = climb v g.left := (g.climbs.trans (climb_self _)).symm
  rw [e,drift_climb]
  have a := h.inward_good
  refine ⟨drift y M (xyGain h.gain_mid),_,?_,?_,Both.refl _⟩
  · have s : a.first.stampK ℓ = h.full_good.second.stampK ℓ :=
      Subtype.ext (congrArg (ρ) q.echo₁)
    rw [TripStep,s]
    exact (Hops.symm f₂).propagate M (xyGain h.gain₁) _ _
      (a.first.start_le a.mid) (a.first.finish_le a.start.halt)
  · exact (Hops.symm f₁).propagate M (xyGain h.gain₂) _ _
      (a.second.start_le a.pen) (a.second.finish_le a.mid)

end Proper
end Square

section Rise
variable {q : Couple} {t : q.Sight R ℓ} {d : Pole}
  {M : R.OSat (realAxis q.y) d}
  {F : Sat (t.S.X 1) (t.S.X 1) (xyRay ℓ (.unary true d))}

variable (t M F) in
def Follows : Prop :=
  ∀ {a b b' D D'} (h : D = shape ℓ a b) (h' : D' = shape ℓ a b'),
    0 ≤ mass a → ∀ (i : b+d ≤ b') (j : D+ρ (.unary true d) ≤ D'),
    t.δ.map ((q.K R).map (𝟙 _) (M.app b b' i)) ≫ (t.tube h').hom =
      (t.tube h).hom ≫ F.Γ.app D D' j

lemma Follows.climb (g : Follows t M F)
    {a b a' b' D D'} (h : D = shape ℓ a b) (h' : D' = shape ℓ a' b')
    (w : 0 ≤ mass a) (u : a ≤ a') (i : b+d ≤ b')
    (j : D+ρ (.unary true d) ≤ D') :
    t.δ.map ((q.K R).map ((q.wx R).go u) (M.app b b' i)) ≫ (t.tube h').hom =
      (t.tube h).hom ≫ F.Γ.app D D' j := by
  let e := shape ℓ a b'
  have l : D+ρ (.unary true d) ≤ e := by
    unfold e
    rw [h,← xy_boost,← xy_boost,← map_add, add_assoc]
    exact (ρ).monotone' (add_le_add le_rfl ((map_add (Twist.unaryHom true) b d).ge.trans
      ((Twist.unaryHom true).monotone' i)))
  have k : e ≤ D' := h'.symm ▸ shape_mono ℓ u le_rfl
  have m := t.tube_go rfl h' u le_rfl k
  have n : (q.wy R).go (le_refl b') = 𝟙 _ := by simp
  rw [n] at m
  rw [← Category.id_comp ((q.wx R).go u), ← Category.comp_id (M.app b b' i),
    Kronecker.map_comp,t.δ.map_comp,Category.assoc,m,
    ← Category.assoc,g h rfl w i l,Category.assoc]
  exact congrArg (_ ≫ ·) (F.Γ.post l (homOfLE k))

variable {i j : Bool} {p : Port i} {r : Port j}

lemma Follows.code (g : Follows t M F)
    (hp : p.Good)
    (u : p.boosted false ≤ r.boosted false)
    (v : p.boosted true + d ≤ r.boosted true)
    (k : ρ p.halt.padded + ρ (.unary true d) ≤ ρ r.halt.padded)
    {L : R.arch q.x (p.s false) (p.t false) ⟶ R.arch q.x (r.s false) (r.t false)}
    {N : R.arch q.y (p.s true) (p.t true) ⟶ R.arch q.y (r.s true) (r.t true)}
    (l : p.rd R q.x false ≫ L = (q.wx R).go u ≫ r.rd R q.x false)
    (n : p.rd R q.y true ≫ N = M.app _ _ v ≫ r.rd R q.y true) :
    p.encode t ≫ t.δ.map ((q.K R).map L N) =
      F.Γ.app _ _ k ≫ r.encode t := by
  rw [← cancel_epi (p.launch t).hom,Port.launch_encode_assoc,
    ← Category.assoc _ (F.Γ.app _ _ k),Port.launch,
    ← g.climb p.entry r.entry (hp.wide _) u v k,
    Category.assoc,r.launch_encode,
    ← t.δ.map_comp,← t.δ.map_comp,Port.printPage,Port.printPage,
    ← Kronecker.map_comp,← Kronecker.map_comp,l,n]

end Rise

lemma Port.split_gain {i j} {p : Port i} {r : Port j} {d : Pole}
    (h : p.halt.padded + .unary true d ≤ r.halt.padded) :
    p.boosted false ≤ r.boosted false ∧ p.boosted true + d ≤ r.boosted true := by
  rw [padded_eq,padded_eq,Twist.le_def] at h
  exact ⟨by simpa using h.1 false, by simpa using h.1 true⟩

lemma glance_crop {D D' : Pole} {s t s' t' : ℝ} (x : ℝ)
    (h : D.Loads s) (h' : D'.Loads s') (u : D ≤ D') (l : s' ≤ s) (r : t' ≤ t) :
    glance R x D s t ≫ crop R x s t s' t' =
    (R.sWire (realAxis x)).go u ≫ glance R x D' s' t' :=
  (Pane.read_crop _ (R.binary_sWire _) l r (h.below _)).trans
    (Pane.go_read (R.binary_sWire _) (h'.meets _).fits u).symm

namespace Square

variable {q : Square} (M : SqLeg R q)

lemma leg_glance {D D' : Pole} (h : D.Loads 0) (h' : D'.Loads 0)
    (u : D + q.γ • B ≤ D') (t) :
    glance R q.y D 0 t ≫ M.on R t =
    M.app _ _ u ≫ glance R q.y D' 0 t := by
  have pay (s : ℝ) : (q.γ • B).PaysArch s s := by
    intro x hx
    simp [B,Pole.atBase_inl, show x.base = _ from hx]
  exact Sat.read_onPane (R.binary_sWire _) (R.binary_sWire _) M
    (Pole.CanSwing.move ⟨pay _,pay _⟩) (h.below _) u (h'.meets _).fits

def leftRise : q.full.start.page R q.toCouple ⟶ q.inward.finish.page R q.toCouple :=
  (q.K R).map (crop R q.x q.p q.t' q.p q.z) (M.on R q.a)

def rightRise : q.full.finish.page R q.toCouple ⟶ q.inward.start.page R q.toCouple :=
  (q.K R).map (𝟙 _) (M.on R q.u')

namespace Proper
variable (h : Proper T q)
include h

section
variable {M} {t : q.Sight R ℓ} {F : Sat (t.S.X 1) (t.S.X 1) (xyRay ℓ q.liftFee)}

lemma left_code (g : Follows t M F) :
    q.full.start.encode t ≫ t.δ.map (leftRise M) =
      F.Γ.app _ _ h.end_gain ≫ q.inward.finish.encode t := by
  obtain ⟨u,v⟩ := Port.split_gain (r := q.inward.finish) h.gain_end
  exact g.code h.full_good.start u v _
    (glance_crop _ (q.full.start.loads _) (q.inward.finish.loads _) u le_rfl h.long)
    (leg_glance M (q.full.start.loads _) (q.inward.finish.loads _) v q.a)

lemma right_code (g : Follows t M F) :
    q.full.finish.encode t ≫ t.δ.map (rightRise M) =
      F.Γ.app _ _ q.steppe_gain ≫ q.inward.start.encode t := by
  obtain ⟨u,v⟩ := Port.split_gain q.steppe_padded.ge
  refine g.code h.full_good.finish u v _ ?_
    (leg_glance M (q.full.finish.loads _) (q.inward.start.loads _) v q.u')
  exact (Category.comp_id _).trans
    (Pane.go_read (R.binary_sWire _) ((q.inward.start.loads _).meets _).fits u).symm
end

lemma cancel_ticket {F : q.Flight R q.full} {g : q.Flight R q.inward}
    (hF : Ticket h.full_good F) (hg : Ticket h.inward_good g) :
    F ≫ rightRise M ≫ g = leftRise M := by
  apply sight_ext
  intro ℓ t
  obtain ⟨s,c⟩ : ∃ s, Follows t M s := t.yoke M
  obtain ⟨z,j⟩ := h.full_good.journey t.S (𝟙 _)
  have f := hF ℓ t j
  rw [Category.id_comp] at f
  have k := hg ℓ t (h.reflect s j)
  rw [drift,drift,Category.id_comp,Category.assoc z] at k
  have := h.full_good.start.epi t
  rw [← cancel_epi (q.full.start.encode t), t.δ.map_comp,t.δ.map_comp, ← Category.assoc,
    f,h.left_code c,← k, ← h.right_code c]
  simp only [Category.assoc]

end Proper
end Square
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
