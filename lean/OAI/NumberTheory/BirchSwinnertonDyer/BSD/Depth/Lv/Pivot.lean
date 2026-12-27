module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Glide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Lv.Fix


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol BSD.P3.Paired

namespace BSD.Depth.Lv
open Pulse

private lemma card {m : ℕ → ℕ} (h : Poly cost (fun N => m N)) :
    Moderate cost (fun N => Nat.card (Fin (m N))) := by simpa using h.moderate

private lemma shorter {I : Type} {u : I → ℝ} {m n : I → ℕ} (hm : Poly u (fun i => m i))
    (he : ∀ i, n i ≤ m i) : Poly u (fun i => n i) :=
  hm.of_le' fun i => by rw [abs_of_nonneg (by positivity)]; exact_mod_cast he i

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    {r : ℝ} {D : Type*} [Category* D] [Preadditive D]
    {I : Type*} [AddCommGroup I] [One I]

section
variable {X : LCat C r} {p : X ⟶ X} {ρ σ : Power} {s t : Speed}

/-! ## Geometric sums -/

namespace Slack

variable (h : Slack (p - 𝟙 _) ρ s s)
include h

lemma hops {J : Type} {u : J → ℝ} {m : J → ℕ} (hm : Poly u (fun j => m j)) :
    Stride ρ u s s m (fun _ => 0) (fun j => hop p (m j)) :=
  (h.swap_sub.stride _).pow hm

variable [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]
  (d : Stage C r D)

lemma exists_beat :
    ∃ a, Action d (geo ρ s) (geo ρ s) (fun N => wheel p (steps N)) a := by
  let m (N : ℕ) := steps N - 1
  let n (j : Σ N, Fin (m N)) := j.2.val + 1
  have hm : Poly cost (fun N => m N) := shorter poly_steps fun _ => Nat.sub_le ..
  have hn : Poly (fun j => cost j.1) (fun j => n j) :=
    shorter (hm.comp Sigma.fst) fun j => j.2.isLt
  have k : Stride ρ cost s s (fun _ => 1) (fun _ => 0)
      (fun N => ∑ i : Fin (m N), hop p (i.val+1)) :=
    .sum (.const ..) (card hm) ((h.hops hn).shorten fun _ => Nat.succ_pos _)
  obtain ⟨_,ha,_⟩ := k.same (fun _ => Nat.one_pos) (fun _ => le_rfl) d
  exact ⟨_, (ha.add Action.id).congr fun N => (wheel_pos _ _ (steps_pos N)).symm⟩

/-- Geometric sum at one pivot. -/
def beat : d.star X ⟶ d.star X := (h.exists_beat d).choose

lemma action :
    Action d (geo ρ s) (geo ρ s) (fun N => wheel p (steps N)) (h.beat d) :=
  (h.exists_beat d).choose_spec

lemma comm {T : stand X ⟶ stand X} (hf : Operates p (geo ρ s) (geo ρ s) T) :
    d.F.map T ≫ h.beat d = h.beat d ≫ d.F.map T :=
  (((hf.action d).comp (h.action d)).congr (fun _ => wheel_comm ..)).unique
    ((h.action d).comp (hf.action d))

lemma jump (k : Slack (p - 𝟙 _) σ t t) (e : Room X (geo ρ s) (geo σ t)) :
    d.F.map e.jump ≫ k.beat d = h.beat d ≫ d.F.map e.jump :=
  let v := e.operates.action d
  ((v.comp (k.action d)).congr (fun _ => (Category.id_comp _).trans
    (Category.comp_id _).symm)).unique ((h.action d).comp v)

end Slack
end

/-! ## Estimates for powers -/

variable {Q : Pair (LCat C r) I}
    {ρ : Power} {β : Slow} {s t : I → Speed}

/-- Precision path before any level realization. -/
abbrev fly (Q : Pair (LCat C r) I) (N : ℕ) :=
  (rounds Q (steps N)).path

namespace Scheduled

variable (h : Scheduled Q ρ s)
include h

lemma a (i) : Slack (Q.blocks.a i) ρ (s i) (s (i+1)) := by simpa using h .a i
lemma b (i) : Slack (Q.blocks.b i) ρ (s i) (s (i+1+1)) := by simpa using h .b i
lemma c (i) : Slack (Q.blocks.c i) ρ (s i) (s (i+1)) := by simpa using h .c i

lemma boost_x (i : I) : Boost ρ (s i) (s i) (fun N => (fly Q N).x i) :=
  ((h.pivot i).hops poly_steps).congr fun _ => (rounds_x ..).symm

lemma boost_y (i : I) : Boost ρ (s i) (s (i+1)) (fun N => (fly Q N).y i) := by
  let u (j : Σ N, Fin (steps N)) := cost j.1
  let m (j : Σ N, Fin (steps N)) := steps j.1 - 1 - j.2.val
  let n (j : Σ N, Fin (steps N)) := j.2.val
  have hm : Poly u (fun j => m j) :=
    shorter (poly_steps.comp Sigma.fst) fun _ => (Nat.sub_le ..).trans (Nat.sub_le ..)
  have hn : Poly u (fun j => n j) :=
    shorter (poly_steps.comp Sigma.fst) fun j => j.2.isLt.le
  unfold fly
  simp only [rounds_y]
  refine Stride.sum poly_steps (card poly_steps) ?_
  refine (((h.pivot i).hops hn).comp_zero
    ((((h.a i).stride u).add ((h.c i).stride u)).neg.comp_zero ((h.pivot _).hops hm))).shorten ?_
  intro j
  dsimp [m,n]
  omega

end Scheduled

variable [HasTower C] [Linear ℝ C] [TowerCost C] [CostLinear ℝ C]

namespace Scheduled

section
variable (h : Scheduled Q ρ s) (d : Stage C r D)

abbrev car : Pair D I := h.fixed.pair.map d.F

/-- The homotopy tool via geometric sum. -/
def tool : Tool (h.car d) where
  j i := (h.pivot i).beat d
  comm i := (h.pivot i).comm d (h.fixed.pivot i)

variable (hr : β.val.val ≤ ρ.val)
include hr

/-- Uncut action, then dropping the high output. -/
lemma done_x (i : I) (v : Speed) :
    Cut d β v (geo ρ (s i)) (geo ρ (s i)) (fun N => (fly Q N).x i)
      ((h.tool d).path.x i) :=
  (h.boost_x i).keep steps_pos hr v
    (Action.id.sub (((h.fixed.pivot i).action d).comp ((h.pivot i).action d)))

lemma done_y (i : I) (v : Speed) :
    Cut d β v (geo ρ (s i)) (geo ρ (s (i+1))) (fun N => (fly Q N).y i)
      ((h.tool d).path.y i) := by
  have ha := h.fixed.operates .a i
  have hc := h.fixed.operates .c i
  apply (h.boost_y i).keep steps_pos hr v
  exact (((ha.action d).comp ((h.pivot (i+1)).action d)).add
    (((h.pivot i).action d).comp (hc.action d))).neg

end

/-! ## The backwards map -/

variable (hs : Scheduled Q linear s) (ht : Scheduled Q β t) (d : Stage C r D)

/-- Cut on every block; the chain equations by the crossing estimates. -/
def backward : Glide (hs.car d) (ht.car d) where
  x i := (hs.boost_x i).hit d β (t i)
  y i := (hs.boost_y i).hit d β (t (i+1))
  p i :=
    let h := hs.boost_x i
    let x := h.strike d β (t i)
    (x.pivot h (hs.pivot i) (ht.pivot i) (ht.fixed.pivot i)).eq
      (x.pre (hs.fixed.pivot i)) (fun N => (fly Q N).p i)
  a i :=
    let x j := (hs.boost_x j).strike d β (t j)
    let y := (hs.boost_y i).strike d β (t (i+1))
    (((x i).post (hs.boost_x i) (hs.a i) (ht.a i) (ht.fixed.operates .a i)).add
      (y.pivot (hs.boost_y i) (hs.pivot _) (ht.pivot _) (ht.fixed.pivot _))).eq
      ((x (i+1)).pre (hs.fixed.operates .a i)) (fun N => (fly Q N).a i)
  b i :=
    let x j := (hs.boost_x j).strike d β (t j)
    let y j := (hs.boost_y j).strike d β (t (j+1))
    (((x i).post (hs.boost_x i) (hs.b i) (ht.b i) (ht.fixed.operates .b i)).add
      ((y i).post (hs.boost_y i) (hs.c _) (ht.c _) (ht.fixed.operates .c _))).eq
      (((y (i+1)).pre (hs.fixed.operates .a i)).add
        ((x _).pre (hs.fixed.operates .b i))) (fun N => (fly Q N).b i)
  c i :=
    let x j := (hs.boost_x j).strike d β (t j)
    let y := (hs.boost_y i).strike d β (t (i+1))
    ((x i).post (hs.boost_x i) (hs.c i) (ht.c i) (ht.fixed.operates .c i)).eq
      ((y.pre (hs.fixed.pivot i)).add ((x _).pre (hs.fixed.operates .c i)))
      (fun N => (fly Q N).c i)

/-- Comparison for fixed schedules. -/
def ride : Ride (Pair.mapHom d.F (ht.fixed.fast hs.fixed hs.nonneg))
    (ht.tool d) (hs.tool d) where
  sync i := (ht.pivot i).jump d (hs.pivot i) (.exp (hs.nonneg i) β _ _)
  back := hs.backward ht d
  left := by
    have e j := Room.exp (hs.nonneg j) β (t j) (s j)
    ext i
    · exact (((hs.boost_x i).strike d β _).jump_pre (e i)).unique (ht.done_x d le_rfl ..)
    · exact (((hs.boost_y i).strike d β _).jump_pre (e i)).unique (ht.done_y d le_rfl ..)
  right := by
    have e j := Room.exp (hs.nonneg j) β (t j) (s j)
    ext i
    · exact (((hs.boost_x i).strike d β _).jump_post (e _)).unique (hs.done_x d β.property.le ..)
    · exact (((hs.boost_y i).strike d β _).jump_post (e _)).unique (hs.done_y d β.property.le ..)

end Scheduled
end BSD.Depth.Lv


namespace BSD.Depth.Lv

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
    [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C]
    {r : ℝ} {D : Type*} [Category* D] [Preadditive D] {d : Stage C r D}
    {β : Slow}

section
variable {X : LCat C r} {p : X ⟶ X} {s t : Speed}
    (n : Nursery β d.F X) (hs : ∀ t, Slack (p - 𝟙 _) β t t)

/-- Beat on the union. -/
def play : n.pool ⟶ n.pool :=
  n.desc (fun t => (hs t).beat d ≫ n.leg t) (fun {t u} e => by
    rw [← Category.assoc, (hs t).jump d (hs u) (.rise X β e), Category.assoc, n.rise e])

@[reassoc]
lemma leg_play : n.leg t ≫ play n hs = (hs t).beat d ≫ n.leg t := n.leg_desc ..

lemma send_beat (h : Slack (p - 𝟙 _) linear s s) :
    n.send h.source s ≫ h.beat d = play n hs ≫ n.send h.source s := by
  refine n.hom_ext fun t => ?_
  rw [n.leg_send_assoc, leg_play_assoc, n.leg_send]
  exact (hs t).jump d h _

end

variable {I : Type*} [AddCommGroup I] [One I]
    {Q : Pair (LCat C r) I} {s t : I → Speed}
    {n : ∀ i, Nursery β d.F (Q.R i)}

namespace Scheduled

variable (hs : Scheduled Q linear s) (ht : Scheduled Q β t) (u : Taken Q n)

omit [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C] in
/-- Vary common multiplier to hit any speed on the given lane. -/
lemma reaches (ht : Scheduled Q β t) (i : I) (v : Speed) :
    ∃ u, Scheduled Q β u ∧ u i = v := by
  let c := (v:ℝ) / t i
  have cp : 0 < c := div_pos v.pos (t i).pos
  let u : I → Speed := fun j => ⟨c * t j, mul_pos cp (t j).pos⟩
  refine ⟨u, fun τ j => ?_,Subtype.ext (div_mul_cancel₀ _ (t i).pos.ne')⟩
  obtain ⟨hx,hy,l,hl,hfit⟩ := ht τ j
  refine ⟨hx,hy,l,hl,?_,fun e => False.elim (β.property.ne e)⟩
  exact (mul_assoc ..).trans_lt (mul_lt_mul_of_pos_left hfit.1 cp)

/-- Union homotopy tool. -/
def chief : Tool u.pair where
  j i := play (n i) ((hs.pivot i).slower β)
  comm i := by
    refine (n i).hom_ext fun v => ?_
    obtain ⟨_,k,rfl⟩ := (hs.temper β).reaches i v
    have hg := u.pivot i
    have ha := k.fixed.pivot i
    rw [hg.square_assoc ha, leg_play, leg_play_assoc, hg.square ha,
      ← Category.assoc, ((hs.pivot i).slower β _).comm d ha, Category.assoc]

lemma sync_leg : Sync (ht.fixed.leg u) (ht.tool d) (hs.chief u) :=
  fun i => leg_play (n i) _

lemma sync_send : Sync (u.send hs.fixed hs.nonneg) (hs.chief u) (hs.tool d) :=
  fun i => send_beat (n i) _ (hs.pivot i)

/-- Return map into the union. -/
def returnMap : Glide (hs.car d) u.pair :=
  let ht := hs.temper β
  (hs.ride ht d).back.post (ht.fixed.leg u)

/-- Independence of intermediate slower levels. -/
lemma any_return : (hs.ride ht d).back.post (ht.fixed.leg u) = hs.returnMap u := by
  let t' := fun i => Lv.temper β (s i)
  ext i
  · exact ((hs.boost_x i).strike d β (t i)).leg ((hs.boost_x i).strike d β (t' i)) (n i)
  · exact ((hs.boost_y i).strike d β (t _)).leg ((hs.boost_y i).strike d β (t' _)) (n (i+1))

lemma leg_ext (ht : Scheduled Q β t) (u : Taken Q n) {f g : Glide u.pair u.pair}
    (h : ∀ {t'} (k : Scheduled Q β t'),
      f.pre (k.fixed.leg u) = g.pre (k.fixed.leg u)) : f = g := by
  ext i
  · refine (n i).hom_ext fun v => ?_
    obtain ⟨_,k,rfl⟩ := ht.reaches i v
    exact congrArg (fun a => a.x i) (h k)
  · refine (n i).hom_ext fun v => ?_
    obtain ⟨_,k,rfl⟩ := ht.reaches i v
    exact congrArg (fun a => a.y i) (h k)

/-- Union-side composite. -/
lemma send_return :
    (hs.returnMap u).pre (u.send hs.fixed hs.nonneg) = (hs.chief u).path := by
  refine (hs.temper β).leg_ext u fun k => ?_
  rw [Glide.pre_pre, Fixed.leg_send, ← hs.any_return k, ← Glide.pre_post, Ride.left]
  exact (hs.sync_leg k u).path.symm

/-- Comparison from union to exponential levels. -/
def rideSend : Ride (u.send hs.fixed hs.nonneg) (hs.chief u) (hs.tool d) where
  sync := hs.sync_send u
  back := hs.returnMap u
  left := hs.send_return u
  right := by
    rw [← hs.any_return (hs.temper β), Glide.post_post, Fixed.leg_send, Ride.right]

/-- Comparison from fixed slower levels to union. -/
def rideLeg : Ride (ht.fixed.leg u) (ht.tool d) (hs.chief u) where
  sync := hs.sync_leg ht u
  back := (hs.ride ht d).back.pre (u.send hs.fixed hs.nonneg)
  left := by rw [Glide.pre_pre, Fixed.leg_send, Ride.left]
  right := by rw [Glide.pre_post, hs.any_return, hs.send_return]

end Scheduled

/-! ## Single-pivot specialization -/

namespace Single

variable {X : LCat C r} {p : X ⟶ X} {s t : Speed}

/-- Same lane and pivot in every degree. -/
@[instance_reducible]
def solo (p : X ⟶ X) : Pair (LCat C r) ℤ where
  R _ := X
  blocks := ⟨0,0,0,fun _ => p⟩
  isDiff := by constructor <;> simp

omit [HasTower C] [Linear ℝ C] [CostLinear ℝ C] [TowerCost C] in
lemma schedule {ρ : Power} (h : Slack (p - 𝟙 _) ρ s s) :
    Scheduled (solo p) ρ (fun _ => s) := by
  have h0 : Slack (0 : X ⟶ X) ρ s s :=
    let ⟨_,_,k⟩ := h.bound
    ⟨h.source,h.source,_,DBound.zero,k⟩
  have h' : Slack ((0:X ⟶ X) - 0) ρ s s := by rwa [sub_zero]
  intro τ i
  cases τ
  · exact h'
  · exact h'
  · exact h'
  · exact h

variable (d : Stage C r D) {n : Nursery β d.F X}
    {a : stand X ⟶ stand X} {g : n.pool ⟶ n.pool}

lemma leg (h : Slack (p - 𝟙 _) β t t)
    (ha : Operates p (geo β t) (geo β t) a)
    (hg : Pools n n p g) :
    Nonempty (Runup (d.F.map a) g (n.leg t)) := by
  obtain ⟨_,h'⟩ := h.faster
  let u := Taken.of (solo p) (fun _ => n)
  rw [ha.unique ((schedule h).fixed.pivot 0), hg.unique (u.pivot 0)]
  exact ⟨((schedule h').rideLeg (schedule h) u).runup 0⟩

lemma send (h : Slack (p - 𝟙 _) linear s s)
    (hg : Pools n n p g)
    (ha : Operates p (geo linear s) (geo linear s) a) :
    Nonempty (Runup g (d.F.map a) (n.send h.source s)) := by
  let u := Taken.of (solo p) (fun _ => n)
  rw [ha.unique ((schedule h).fixed.pivot 0), hg.unique (u.pivot 0)]
  exact ⟨((schedule h).rideSend u).runup 0⟩

end Single
end BSD.Depth.Lv

end OAI.NumberTheory.BirchSwinnertonDyer
