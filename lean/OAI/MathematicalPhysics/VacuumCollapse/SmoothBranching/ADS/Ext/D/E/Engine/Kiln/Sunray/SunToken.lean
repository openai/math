module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Admission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Target
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foil
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Separating the landing rights

For a Cut token, correct raw G hard by a corresponding E reading from
each part, individually (compare also `Band.Slow.Shear`). The resulting
token for part i can come only from that part; and any resonant output at
raw G must then have taken exactly the right token from every part.

There is also geometry to this. On a cohort with fixed nonzero token, while
still allowing mixed cell locations, we construct a mesh: positive
combinations of cohort legs with a tube condition where they may propagate.
This is used to infer overlap even though the mechanism doing the propagation
doesn't have to be purely local.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Sunray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

set_option synthInstance.maxSize 512 -- labels, products with deep module instances

open ZoomCalc Place Aurora G.Head

noncomputable section
variable [Request] [Design] [Forecast] [Zoom]
variable {m : Menu}

def liftScore : G.Head.Score m K →ₗ[K] Label m where
  toFun g := (0,fun h => ((g h).1,0))
  map_add' := by
    intro x y
    apply Prod.ext (zero_add _).symm
    funext h
    exact Prod.ext rfl (zero_add _).symm
  map_smul' := by
    intro x y
    apply Prod.ext (smul_zero _).symm
    funext h
    exact Prod.ext rfl (smul_zero _).symm

def stub (t : Target m) : Chit m K →ₗ[K] Label m := liftScore.comp (Shear.receipt t)

def tokens (i : Part) : Slate m K →ₗ[K] Label m where
  toFun y := ∑ t, ∑ e, stub t (y ((Shear.edge t e).hit i))
  map_add' := by intros; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

def token (i : Part) : Label m →ₗ[K] Label m where
  toFun l := tokens i l.1.1 + liftScore l.2
  map_add' := by
    intro x y
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    exact add_add_add_comm ..
  map_smul' := by intros; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]

lemma token_zero (i : Part) (g : G.Head.Score m K) : token i (0,g) = liftScore g := by
  change tokens (m:=m) i 0 + liftScore g = _
  rw [map_zero, zero_add]

lemma stub_cap (t : Target m) (e : Bool) (i : Part) (x : Chit m K) :
    stub t (((Shear.edge t e).hit i).cap x) = stub t x := by
  refine Prod.ext rfl ?_
  funext h
  refine Prod.ext ?_ rfl
  change (Shear.receipt t _ h).1 = (Shear.receipt t _ h).1
  rw [Shear.receipt_apply, Shear.receipt_apply]
  split
  · rw [Ray.cap_at, ite_eq_left ⟨le_rfl,trivial⟩, Ray.cap_at, ite_eq_left ⟨le_rfl,trivial⟩]
  · rfl

lemma tokens_eq (y : Slate m K) (i : Part) :
    tokens i y = ∑ t, ∑ e, stub t (y ((Shear.edge t e).hit i)) := rfl

lemma token_debit [Wire] {y : Slate m K} (hy : Shear.Young y) (i : Part) (k : K) :
    token i (wire k y,Slate.copy y) = tokens i y := by
  change tokens i (rect y) + liftScore (Slate.copy y) = _
  have h (t : Target m) (e) := Wire.law.rect_root (Shear.edge t e) (.inl rfl) (fun r => hy r t) i
  rw [tokens_eq,tokens_eq,Shear.copy_eq]
  simp only [h,map_sub,stub_cap,Finset.sum_sub_distrib,map_sum]
  exact sub_add_cancel _ _

omit [Zoom] in
lemma part_hit (t : Target m) (e : Bool) (i : Part) :
    ((Shear.edge t e).hit i).part = i := rfl

lemma tokens_miss {r : Ray m} {i} (ne : r.part ≠ i) (x : Chit m K) :
    tokens i (r.put x) = 0 := by
  rw [tokens_eq]
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro e _
  rw [Ray.put_apply, ite_eq_right, map_zero]
  rintro rfl
  exact ne rfl

lemma tokens_hit (t : Target m) (e : Bool) (i : Part) (x : Chit m K) :
    tokens i (((Shear.edge t e).hit i).put x) = stub t x := by
  rw [tokens_eq, Finset.sum_eq_single t, Finset.sum_eq_single e]
  · rw [Ray.put_apply, ite_eq_left rfl, stub_cap]
  · intro j _ ne
    rw [Ray.put_apply, ite_eq_right, map_zero]
    intro eq
    exact ne (congrArg Prod.fst (eq_of_heq (Ray.mk.inj eq).2))
  · exact fun h => (h (Finset.mem_univ _)).elim
  · intro u _ ne
    apply Finset.sum_eq_zero
    intro j _
    rw [Ray.put_apply, ite_eq_right, map_zero]
    intro eq
    exact ne (Job.cut.inj (congrArg (fun r => r.node.job) eq))
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma young_date {r : Ray m} (hr : r.node.date = 0) (x : Chit m K) :
    Shear.Young (r.put x) :=
  Shear.YoungRay.put (fun _ _ => hr) _

section
variable [Wire] {b : Book} {a : Atlas b} {k : Stem a}

lemma token_miss (hy : Shear.Young k.page) {i} (ne : k.r.part ≠ i) :
    token i k.word = 0 :=
  (token_debit hy _ _).trans (tokens_miss ne _)

lemma token_hit {t : Target b.page} {e i} (hr : k.r = (Shear.edge t e).hit i) :
    token i k.word = stub t k.x := by
  have hy : Shear.Young k.page := young_date (hr ▸ rfl) k.x
  rw [Stem.word,Stem.code,token_debit hy,Stem.page,hr,tokens_hit]
end

/-! ## Slope compatibility of a speaker on a ray -/

def Slants (σ : K) (x : Chit m K) : Prop := x (0,.tick) = σ * x (0,.knot)

namespace Slants
variable {σ : K} {x x' : Chit m K} {r : Ray m}

lemma zero : Slants σ (m:=m) 0 := (mul_zero _).symm

lemma sub (h : Slants σ x) (h' : Slants σ x') : Slants σ (x-x') := by
  rw [Slants, Pi.sub_apply, Pi.sub_apply, mul_sub, h,h']

lemma cap (h : Slants σ x) (r : Ray m) : Slants σ (r.cap x) := by
  rw [Slants,Ray.cap_at,ite_eq_left ⟨Fin.zero_le _,trivial⟩,
    Ray.cap_at,ite_eq_left ⟨Fin.zero_le _,trivial⟩]
  exact h

lemma put (h : Slants σ x) (r s : Ray m) : Slants σ (r.put x s) := by
  rw [Ray.put_apply]
  split
  · exact h.cap _
  · exact zero

variable [Wire] {t : Target m}

lemma tap_cut (h : Slants σ x) (hy : Shear.Young (r.put x)) (e : Bool) :
    Slants σ (tap (r.put x) (Shear.edge t e)) := by
  have d := Wire.law.tap_ok.mark (r.put x) (Shear.edge t e) (.inl rfl) (fun s => hy s t)
  rw [Slants,d _ le_rfl, d _ le_rfl]
  exact h.put r ((Shear.edge t e).hit dims.mark)

lemma at_root (hr : r.node.date = 0) (x : Chit m K) : (tap (r.put x)).At r.node := by
  intro a ne
  by_contra not
  apply ne
  funext i
  apply AddSubgroup.mem_bot.1
  refine Wire.law.tap_ok.band _ _ _ _ ?_
  intro s _ hs
  rw [Ray.put_apply, ite_eq_right]
  · exact AddSubgroup.zero_mem _
  · rintro rfl
    rcases hs with h|h
    · exact not h.symm
    · rw [hr] at h
      exact (Fin.zero_le _).not_gt h

lemma of_rect (h : Slants σ x) (hr : r.node = .root (.cut t)) (s : Ray m) :
    Slants σ (rect (r.put x) s) := by
  have rd : r.node.date = 0 := by rw [hr]; rfl
  by_cases hs : s.node = r.node
  · have hy := young_date rd x
    obtain ⟨n,l⟩ := s
    have eq : n = _ := hs.trans hr
    subst n
    change Slants σ (rect (r.put x) ((Shear.edge t l.1).hit l.2))
    rw [Wire.law.rect_root _ (.inl rfl) (fun v => hy v t)]
    exact (h.put _ _).sub ((h.tap_cut hy _).cap _)
  · rw [rect_eq,Pi.sub_apply]
    apply (h.put _ _).sub
    suffices Place.pay (tap (r.put x)) s = 0 from this ▸ zero
    by_contra ne
    rcases Wire.law.pay_in (at_root rd x) s ne with he|⟨_,he⟩
    · exact hs he
    rw [hr,Node.prev_root] at he
    cases he

lemma cut (h : Slants σ x) (hy : Shear.Young (r.put x)) :
    Slants σ (Slate.cut t (r.put x)) := by
  change Slants σ (∑ e, tap (r.put x) (Shear.edge t e))
  rw [Slants,Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun e _ => h.tap_cut hy e)

end Slants

variable {b : Book} {a : Atlas b}

lemma cellared [Wire] {k : Stem a} {t : Target b.page} {σ : K}
    (hr : k.r.node = .root (.cut t)) (h : Slants σ k.x) :
    Show.Cellared t σ k.word := by
  have y : k.page.Owned (.cut t) := by
    intro s ne
    rw [Stem.page, Ray.put_apply] at ne
    split at ne
    · subst s; rw [hr]
    · exact (ne rfl).elim
  have eq : k.word.2 = Shear.receipt t (Slate.cut t k.page) := Wire.law.copy_owned y
  exact {
    raw := by
      rw [eq,Shear.receipt_apply, ite_eq_left rfl]
      have sl : Slants σ (Slate.cut t k.page) :=
        h.cut (young_date (by rw [hr];rfl) _)
      exact ⟨_,rfl, congrArg t.embed sl⟩
    other ne := by rw [eq,Shear.receipt_apply, ite_eq_right ne]
    code := h.of_rect hr
  }

/-! ## Mesh -/

variable {j : Jar b} (s : Show j) (k : Part → Stem j.a)

def cone (d : SeatPoint) (l : Label b.page) : Prop :=
  ∃ α : Part → K, (∀ i, 0 ≤ α i) ∧ l = ∑ i, α i • (k i).word ∧
    ((∀ i, 0 < α i → s.Speaks d (k i)) ∨
      ((∀ i, 0 < α i) ∧ ∃ θ, ∀ i, s.Speaks (d.1,θ,d.2.2) (k i)))

lemma cone_zero (d) : cone s k d 0 := by
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_, Or.inl (fun _ h => (lt_irrefl _ h).elim)⟩
  simp only [zero_smul, Finset.sum_const_zero]

variable {s k} {d d' : SeatPoint} {l l' : Label b.page}

lemma cone_add (h : cone s k d l) (h' : cone s k d l') : cone s k d (l+l') := by
  obtain ⟨α,a,rfl,g⟩ := h
  obtain ⟨β,b,rfl,h⟩ := h'
  refine ⟨fun i => α i + β i, fun i => add_nonneg (a i) (b i), ?_, ?_⟩
  · simp only [add_smul,Finset.sum_add_distrib]
  rcases g with g|g
  · rcases h with h|h
    · left
      intro i pos
      by_cases e : 0 < α i
      · exact g i e
      · exact h i (pos.trans_le (add_le_of_nonpos_left (le_of_not_gt e)))
    · exact Or.inr ⟨fun i => add_pos_of_nonneg_of_pos (a i) (h.1 i), h.2⟩
  · exact Or.inr ⟨fun i => add_pos_of_pos_of_nonneg (g.1 i) (b i), g.2⟩

lemma single_combination (i) (α : K) :
    α • (k i).word = ∑ p, (if p = i then α else 0) • (k p).word := by
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro _ _ ne; rw [ite_eq_right ne,zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma cone_single (i) (speak : s.Speaks d (k i)) {α : K} (ha : 0 ≤ α) :
    cone s k d (α • (k i).word) := by
  refine ⟨_, fun _ => ite_nonneg ha le_rfl, single_combination i α, Or.inl ?_⟩
  intro p pos
  split at pos
  · subst p; exact speak
  · exact (lt_irrefl _ pos).elim

lemma cone_here (i) (speak : s.Speaks d (k i)) : cone s k d (k i).word := by
  simpa only [one_smul] using cone_single i speak zero_le_one

lemma cone_small (sturdy : s.Sturdy) (bd : 0 < b.d)
    (h₁ : d'.1 = d.1) (h₂ : d'.2.1 = d.2.1)
    (near : Price (101*b.d) (d'.2.2-d.2.2)) (h : cone s k d l) :
    cone s k d' l := by
  have move {u : Stem j.a} {θ} (sp : s.Speaks (d.1,θ,d.2.2) u) :
      s.Speaks (d.1,θ,d'.2.2) u := by
    refine (sturdy.small sp.active.lit (Price.high ?_ (show _ < 101*b.d by linarith only [bd]))).speaks.mp sp
    change Price _ (d.1-d.1, θ-θ, _)
    rw [sub_self,sub_self]
    exact ⟨.zero,.zero,near⟩
  obtain ⟨α,a,rfl,g⟩ := h
  rw [show d' = (d.1,d.2.1,d'.2.2) by rw [←h₁,←h₂]]
  refine ⟨_,a,rfl,?_⟩
  rcases g with here|⟨full,θ,all⟩
  · exact Or.inl (fun i hi => move (here i hi))
  · exact Or.inr ⟨full,θ,fun i => move (all i)⟩

structure Tickets (k : Part → Stem j.a) (w : Label b.page) : Prop where
  paid (i) : token i (k i).word = w
  free {i p} : p ≠ i → token i (k p).word = 0
  value : w ≠ 0

namespace Tickets
variable {w : Label b.page} (T : Tickets k w)
include T

lemma read (i : Part) (α : Part → K) :
    token i (∑ p, α p • (k p).word) = α i • w := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul,T.paid]
  · intro p _ ne
    rw [map_smul,T.free ne,smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma unique {α β : Part → K}
    (h : ∑ p, α p • (k p).word = ∑ p, β p • (k p).word) : α = β := by
  funext i
  apply smul_left_injective K T.value
  dsimp only
  rw [← T.read i α, ← T.read i β,h]

lemma clock (θ) {g} (h : cone s k d (0,g)) :
    cone s k (d.1,θ,d.2.2) (0,g) := by
  obtain ⟨α,a,e,u⟩ := h
  have cost (i) : α i • w = liftScore g := by rw [← T.read i α, ←e, token_zero]
  refine ⟨_,a,e,?_⟩
  rcases u with here|all
  · by_cases h : ∃ i, 0 < α i
    · obtain ⟨i,hi⟩ := h
      have full (p) : 0 < α p := by
        rwa [smul_left_injective K T.value ((cost p).trans (cost i).symm)]
      exact Or.inr ⟨full,d.2.1,fun p => here p (full p)⟩
    · exact Or.inl (fun i hi => (h ⟨i,hi⟩).elim)
  · exact Or.inr all

lemma proper {α : Part → K} {i p} (hi : α i = 0) (hp : 0 < α p)
    (h : cone s k d (∑ r, α r • (k r).word)) :
    s.Speaks d (k p) := by
  obtain ⟨β,-,e,u⟩ := h
  cases T.unique e
  rcases u with here|all
  · exact here p hp
  · exact ((all.1 i).ne' hi).elim

lemma speaks {I : Finset Part} (proper : I ≠ Finset.univ)
    (h : cone s k d (∑ p ∈ I, (k p).word)) :
    ∀ i ∈ I, s.Speaks d (k i) := by
  obtain ⟨p,hp⟩ : ∃ p, p ∉ I :=
    not_forall.mp (fun all => proper (Finset.eq_univ_of_forall all))
  let α : Part → K := fun r => if r ∈ I then 1 else 0
  intro i hi
  apply T.proper (show α p = 0 from ite_eq_right hp) (show 0 < α i by rw [show α i = 1 from ite_eq_left hi]; exact one_pos)
  have e : ∑ r, α r • (k r).word = ∑ p ∈ I, (k p).word := by
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [show α r = 1 from ite_eq_left hr,one_smul]
    · intro r _ ne
      rw [show α r = 0 from ite_eq_right ne,zero_smul]
  rwa [e]

lemma meet (h : cone s k d (∑ p, (k p).word)) :
    ∃ θ, ∀ p, s.Speaks (d.1,θ,d.2.2) (k p) := by
  obtain ⟨α,-,e,u⟩ := h
  cases T.unique (α:=fun _ => 1) (β:=α) (by simpa only [one_smul] using e)
  rcases u with here|all
  · exact ⟨d.2.1,fun p => here p one_pos⟩
  · exact all.2

variable [Wire]

/-- Even though the equation can have feedback along a ray from another
seat, a speaking stem whose word is in the cone can carry only one of our
directions. Its source must already have that direction speaking. -/
lemma collapse {v : Stem j.a}
    (hy : Shear.Young v.page) (ne : v.code ≠ 0)
    (h : cone s k d v.word) :
    ∃ i, s.Speaks d (k i) ∧ ∃ c : K, 0 < c ∧ v.word = c • (k i).word := by
  obtain ⟨α,a,e,-⟩ := id h
  have zero {p} (hne : p ≠ v.r.part) : α p = 0 := by
    apply smul_left_injective K T.value
    dsimp only
    rw [←T.read p α,←e,token_miss hy hne.symm, zero_smul]
  obtain ⟨p,hp⟩ := exists_ne v.r.part
  have eq := e
  rw [Finset.sum_eq_single v.r.part] at eq
  · have pos : 0 < α v.r.part := by
      refine (a _).lt_of_ne ?_
      intro z
      rw [←z,zero_smul] at eq
      exact ne (congrArg Prod.fst eq)
    exact ⟨_, T.proper (zero hp) pos (e ▸ h), _, pos, eq⟩
  · intro _ _ hn
    rw [zero hn,zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit T in
lemma ray_eq {u v : Stem j.a} (hu : s.Speaks d u) (hv : s.Speaks d v)
    {c : K} (nc : 0 < c) (eq : v.word = c • u.word) :
    v.r = u.r := by
  have t : v.code.point = v.r := (Wire.law.unique_ray ⟨hv.visible,hv.ne,rfl⟩).1
  have vp : v.code.AtRay u.r (c • u.x) := by
    refine ⟨?_,smul_ne_zero nc.ne' hu.ne,?_⟩
    · intro q hn
      rw [Pi.smul_apply,hu.visible q hn,smul_zero]
    · rw [Ray.put_smul,map_smul]
      exact congrArg (fun z => z.1.1) eq
  exact t.symm.trans (Wire.law.unique_ray vp).1

/-- Feedback along the ray preserves the cone. -/
lemma ride (gram : s.Grammar)
    (cell : ∀ {i i' job job'}, s.Active d i job → s.Active d i' job' → i = i')
    (open_d : s.Open d.2.2)
    {v : Stem j.a} (hv : s.Speaks d v) (hv' : s.Speaks d' v)
    (h : cone s k d v.word) : cone s k d' v.word := by
  obtain ⟨i,hi,c,hc,eq⟩ := T.collapse (gram.young hv.entry open_d) (gram.read hv).ne h
  have ray := ray_eq hi hv hc eq
  have job : v.job = (k i).job := congrArg (fun r => r.node.job) ray
  have place := cell hv.active hi.active
  rw [eq]
  refine cone_single i ⟨?_,hi.visible,hi.ne,hi.budget,?_⟩ hc.le
  · rw [←place,←job]
    exact hv'.active
  · rw [←place,←job,←ray]
    exact hv'.hit

end Tickets

/-! ## Splitting at cut targets

At a cut stage we must retain the slowness tests shearing launch keys.
Shears preserve address; consequently we can freely split by address.
-/

open Classical
open scoped ZoomCalc.Tablet

abbrev Address (b : Book) := Job b.page × K × K

def address (v : Stem a) : Address b := (v.job,v.x (0,.knot),v.x (0,.tick))

lemma address_shift (v : Stem a) (q n) : address (v.shift q n) = address v := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change v.r.shift _ _ _ v.x _ = _
    rw [Shear.ray_apply,ite_eq_right,add_zero]
    rfl
    exact fun h => by cases h.1
  · change v.r.shift _ _ _ v.x _ = _
    rw [Shear.ray_apply,ite_eq_right,add_zero]
    rfl
    exact fun h => by cases h.1

def piece (F : Kick a) (w : Address b) : Kick a :=
  fun v => if address v = w then F v else 0

lemma used {F : Kick a} {w v} (h : piece F w v ≠ 0) : F v ≠ 0 ∧ address v = w := by
  rw [piece] at h
  split at h
  · exact ⟨h,by assumption⟩
  · exact (h rfl).elim

lemma piece_price {F : Kick a} {p} (h : Price p F) : Price p (piece F) := by
  intro w v
  rw [piece]
  split
  · exact h v
  · exact .zero

lemma piece_lift {F : Kick j.a} (call : s.Call F) :
    LiftsOn (fun z : Address b × Stem j.a × KV 4 => piece F z.1 z.2.1 z.2.2)
      {z | CartInt z.1.2 ∧ ∀ i, IntK (z.2.1.2.2 i)} := by
  simp only [piece, ite_apply, Pi.zero_apply]
  refine LiftsOn.if_then_else ?_
    (call.setUp.lift.comp LiftsOn.id.snd (fun _ h => h.2)) (.const _)
  simp only [Prod.ext_iff (α:=Job b.page), address]
  apply LiftsOn.and
  · exact (LiftsOn.id.snd.fst.snd.fst.standard (fun r : Ray b.page => r.node.job)).eq LiftsOn.id.fst.fst
  refine LiftsOn.eq_cartInt ?_ LiftsOn.id.fst.snd ?_ (fun _ h => h.1)
  · apply LiftsOn.pair
    all_goals exact LiftsOn.id.snd.fst.snd.snd.apply _
  intro v h
  rintro (_|_) <;> exact h.2 _

lemma piece_call {F : Kick j.a} (call : s.Call F) {w} (int : CartInt w.2) :
    s.Call (piece F w) where
  setUp := {
    fit h := call.setUp.fit (used h).1
    shape c r x := by
      rw [piece]
      split
      · exact call.setUp.shape ..
      · exact ⟨fun _ => by rw [Spark.slow_zero]; exact .const _, fun _ h => (h rfl).elim,
          fun _ _ _ _ => rfl⟩
    lift := (piece_lift call).comp ((LiftsOn.const w).pair LiftsOn.id) (fun _ h => ⟨int,h⟩)
  }
  fare h := call.fare (used h).1

lemma piece_contract {F : Kick j.a} (h : s.Contract F) {w} (int : CartInt w.2) :
    s.Contract (piece F w) where
  call := piece_call h.call int
  sample e v u q i y z vis := by
    by_cases a : address v = w
    · simpa only [piece,address_shift,ite_eq_left a] using h.sample e v u q i y z vis
    · simp only [piece,address_shift,ite_eq_right a,Pi.zero_apply,mul_zero]
      exact .const _

abbrev Window (b : Book) (r : J.Zed) := Job b.page × r.set × r.set

variable {r : J.Zed}

def openAt (t : Window b r) : Address b := (t.1,t.2.1.1.val,t.2.2.1.val)

lemma integral (t : Window b r) : CartInt (openAt t).2 := by
  rintro (_|_)
  · exact t.2.1.1.int
  · exact t.2.2.1.int

lemma open_injective : Function.Injective (openAt (b:=b) (r:=r)) := by
  intro t u e
  rw [openAt,openAt,Prod.mk.injEq,Prod.mk.injEq] at e
  exact Prod.ext e.1 (Prod.ext (Subtype.ext (J.Zed.val_injective e.2.1))
    (Subtype.ext (J.Zed.val_injective e.2.2)))

lemma open_lifts : Lifts (openAt (b:=b) (r:=r)) :=
  LiftsOn.id.fst.pair
    ((J.Zed.lifts_val_iff.mpr LiftsOn.id.snd.fst.val).pair
      (J.Zed.lifts_val_iff.mpr LiftsOn.id.snd.snd.val))

def Covers (s : Show j) (r : J.Zed) :=
  J.Zed.floor (mon (-cost b s.program.level - 1)) ≤ r

lemma window_any (s : Show j) : ∃ r, Covers s r := ⟨_, le_rfl⟩

lemma window_of (s : Show j) (u : Address b) (int : CartInt u.2) :
    ∃ r, Covers s r ∧ ∃ t : Window b r, openAt t = u := by
  let x : J.Zed := ⟨u.2.1,int (.inl ())⟩
  let y : J.Zed := ⟨u.2.2,int (.inr ())⟩
  refine ⟨max _ (max |x| |y|), le_max_left .., (u.1,⟨x,?_⟩,⟨y,?_⟩), rfl⟩
  · rw [J.Zed.mem_set]
    exact (le_max_left ..).trans (le_max_right ..)
  · rw [J.Zed.mem_set]
    exact (le_max_right ..).trans (le_max_right ..)

variable {F : Kick j.a}

lemma Covers.mem (h : Covers s r) (call : s.Call F)
    {v} (hne : F v ≠ 0) : ∃ t : Window b r, openAt t = address v := by
  have bd := (call.setUp.fit (c:=v.c) (r:=v.r) (x:=v.x) hne).budget
  have small (i) : (⟨v.x i, (bd i).int⟩ : J.Zed) ∈ r.set := by
    rw [J.Zed.mem_set]
    apply le_trans _ h
    rw [J.Zed.le_floor,J.Zed.val_abs]
    exact ((bd i).price.high (sub_one_lt _)).abs_lt_mon.le
  exact ⟨(v.job,⟨_,small _⟩,⟨_,small _⟩), rfl⟩

lemma Covers.split [GenericTheory] (h : Covers s r) (call : s.Call F) (v x) :
    (∫ᶻ t : Window b r, piece F (openAt t) v x ∂tabZ _) = F v x := by
  by_cases hh : F v = 0
  · simp only [piece,hh,ite_self,Pi.zero_apply]
    exact tabInt_zero (fun _ => rfl)
  obtain ⟨t,he⟩ := h.mem call hh
  rw [tabInt_single t, piece, ite_eq_left he.symm]
  intro u ne
  rw [piece, ←he, ite_eq_right (open_injective.ne ne.symm), Pi.zero_apply]

end
noncomputable section

open scoped Classical
variable [Request] [Design] [Forecast] [Zoom] {b : Book} {a : Atlas b}

/-! ## Landing on a spoke

A route is a cutting target along with the knot and tick. Given a
cut batch, the masked part for this route

* can be issued under the relaxed cellar rule;
* gives each part the same token, specific to this route.

Thus on masking just one input by a route we know the token for that
part. Reading the response at a nonzero spoke, a token mismatch with
the spoke excludes the route; and zero-frequency outcomes are entirely
excluded.
-/

structure Route (b : Book) where
  t : Target b.page
  k : K
  T : K
  ne : k ≠ 0
  int_k : IntK k
  int_T : IntK T

namespace Route
variable (r : Route b)

def dest : Address b := (.cut r.t, r.k, r.T)

lemma int : CartInt r.dest.2 := by
  rintro (_|_)
  · exact r.int_k
  · exact r.int_T

abbrev spoke := r.t.spoke r.k r.T

def weight : Label b.page := (0,r.spoke 0)

lemma spoke_int {z} (hz : IntK z) : CartInt (r.spoke z) :=
  (r.t.cartInt_spoke).mpr ⟨r.int_k,r.int_T,hz⟩

lemma lift_score (z) : liftScore (r.spoke z) = r.weight := by
  refine Prod.ext rfl ?_
  funext h
  change ((r.spoke z h).1,0) = r.spoke 0 h
  unfold spoke
  rw [r.t.spoke_apply,r.t.spoke_apply]
  split <;> rfl

lemma weight_ne : r.weight ≠ 0 := by
  intro e
  have eq : r.spoke 0 = r.t.spoke 0 0 0 :=
    (congrArg Prod.snd e).trans r.t.spoke_zero.symm
  exact r.ne (r.t.spoke_inj eq).1

lemma weight_injective : Function.Injective (weight (b:=b)) := by
  intro r r' eq
  obtain ⟨h,k,t,-⟩ := r.t.unique_spoke r.ne r'.ne (congrArg Prod.snd eq)
  cases r; cases r'; cases h; cases k; cases t; rfl

lemma dest_injective : Function.Injective (dest (b:=b)) := by
  rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩ eq
  cases eq
  rfl

structure Pass (i : Part) (v : Stem a) : Prop where
  ray : ∃ h, v.r = (sun r.t h).hit i
  head : v.x (0,.head) = 1 ∨ v.x (0,.head) = -1
  knot : v.x (0,.knot) = r.k
  tick : v.x (0,.tick) = r.T

variable {r} {i : Part} {v : Stem a}

lemma Pass.node (h : r.Pass i v) : v.r.node = .root (.cut r.t) := by
  obtain ⟨_,e⟩ := h.ray
  rw [e]; rfl

lemma Pass.part (h : r.Pass i v) : v.r.part = i := by
  obtain ⟨_,e⟩ := h.ray
  rw [e]; rfl

lemma Pass.job (h : r.Pass i v) : v.job = .cut r.t :=
  congrArg Node.job h.node

lemma Pass.address (h : r.Pass i v) : address v = r.dest :=
  Prod.ext h.job (Prod.ext h.knot h.tick)

lemma Pass.token_eq [Wire] (h : r.Pass i v) : token i v.word = r.weight := by
  obtain ⟨_,e⟩ := h.ray
  rw [token_hit e]
  change liftScore (r.t.spoke (v.x (0,.knot)) (v.x (0,.tick)) (∑ g, v.x (0,.foil g))) = _
  rw [h.knot,h.tick,r.lift_score]

lemma Pass.token_zero [Wire] (h : r.Pass i v) {p} (ne : i ≠ p) :
    token p v.word = 0 :=
  token_miss (young_date (by rw [h.node]; rfl) _) (h.part ▸ ne)

lemma Pass.cellared [Wire] (h : r.Pass i v) :
    Show.Cellared r.t (r.T/r.k) v.word :=
  Sunray.cellared h.node (by rw [Slants,h.knot,h.tick,div_mul_cancel₀ _ r.ne])

variable {j : Jar b}

lemma tickets [Wire] {k : Part → Stem j.a}
    (pass : ∀ i, r.Pass i (k i)) : Tickets k r.weight where
  paid i := (pass i).token_eq
  free h := (pass _).token_zero h
  value := r.weight_ne

def mask (r : Route b) (F : Batch a) : Batch a :=
  fun i => piece (F i) r.dest

lemma pass_mask {F : Batch a} (cut : F.Cut) (hne : r.mask F i v ≠ 0) :
    r.Pass i v := by
  obtain ⟨hne,e⟩ := used hne
  obtain ⟨⟨t,h,ray⟩,head,-⟩ := cut hne
  have job : v.job = .cut t := by rw [Stem.job,ray]; rfl
  have ht : t = r.t := Job.cut.inj (job.symm.trans (congrArg Prod.fst e))
  subst t
  exact ⟨⟨h,ray⟩,head,congrArg (fun z => z.2.1) e,congrArg (fun z => z.2.2) e⟩

lemma exists_pass {F : Batch j.a} {v : Stem j.a} {e : Age}
    (good : F.Good j e) (cut : F.Cut) (hne : F i v ≠ 0) :
    ∃ r : Route b, r.Pass i v := by
  obtain ⟨⟨t,h,ray⟩,head,knot⟩ := cut hne
  have card := ((good i).call.setUp.fit (c:=v.c) (r:=v.r) (x:=v.x) hne).budget
  exact ⟨⟨t,_,_,knot,(card _).int,(card _).int⟩,⟨h,ray⟩,head,rfl,rfl⟩

lemma price_mask {F : Batch a} {p} (h : Price p F) (r : Route b) : Price p (r.mask F) :=
  fun i => piece_price (h i) _

abbrev room (r : Route b) (j : Jar b) (e : Age) :=
  spa j e r.t (r.T/r.k)

variable {e : Age}

lemma sound (r : Route b) (v : (e.showing j).Sound) (cut : e.stage = .cut) :
    (r.room j e).Sound where
  program := {
    count := v.program.count
    level := v.program.level
    raw := v.program.raw
    pad := v.program.pad
    pulse := v.program.pulse
    delay := v.program.delay
  }
  x := v.x
  time := v.time
  cellar eq := by
    cases eq
    exact ⟨cut, fun _ _ h => h.2⟩

lemma speaks {v : Stem j.a} {d} (h : (r.room j e).Speaks d v) :
    (e.showing j).Speaks d v where
  active := {
    lit := h.active.lit
    slot :=
      let u := h.active.slot
      ⟨u.works,u.booked.1,u.shutter,u.window,u.pulse⟩
  }
  visible := h.visible
  ne := h.ne
  budget := h.budget
  hit := ⟨h.hit.job,h.hit.allows,h.hit.onRay⟩

lemma contract [Wire] (r : Route b) {F : Batch j.a} (good : F.Good j e)
    (cut : F.Cut) (i) : (r.room j e).Contract (r.mask F i) where
  call := by
    have v := piece_call (good i).call r.int
    refine ⟨⟨?_, v.setUp.shape, v.setUp.lift⟩, ?_⟩
    · intro c s x ne
      obtain ⟨a,b,d,f,g,h,l⟩ := v.setUp.fit ne
      exact ⟨a, ⟨b,(pass_mask cut ne).job⟩, d, f, g, h, l⟩
    · intro k ne
      obtain ⟨raw,-,light,bill,axi⟩ := v.fare ne
      refine ⟨raw, ?_, fun shut win => ⟨(light shut win).soft,(light shut win).hard⟩,bill,axi⟩
      intro _ _ eq
      cases eq
      exact (pass_mask cut ne).cellared
  sample eq := nomatch eq

/-! ## Receipts -/

lemma coherent [Wire] {v : Part → Stem a} (pass : ∀ i, r.Pass i (v i))
    (vis : ∀ i, (v i).r.Visible (v i).x) {c : a.Cell} (cell : ∀ i, (v i).c = c)
    (zero : (∑ i, (v i).word).1 = 0) :
    ∃ h x, (sun r.t h).node.Dated x ∧ v = leg c (sun r.t h) x := by
  rw [Prod.fst_sum] at zero
  have head (i) : (v i).x ((v i).r.node.date,.head) ≠ 0 := by
    rw [(pass i).node]
    change (v i).x (0,.head) ≠ 0
    rcases (pass i).head with e|e <;> simp [e]
  obtain ⟨-,⟨n,h⟩,x,-,dated,right,-⟩ :=
    Wire.law.mixed (s:=Set.univ) (by intro _ _ _ _ _; exact Set.mem_univ _) _ _
      (fun i => a.lane (v i).c (v i).job)
      (fun i => (pass i).part) (fun _ => trivial) vis head
      ((congrArg _ zero).trans (map_zero _))
  have eq : n = .root (.cut r.t) :=
    (congrArg Ray.node (right dims.mark).1.symm).trans (pass _).node
  subst n
  refine ⟨h, x, dated, ?_⟩
  funext i
  obtain ⟨a,b⟩ := right i
  rw [a] at b
  exact Prod.ext (cell _) (Prod.ext a b)

lemma cap_head (s : Ray b.page) (x : Chit b.page K) :
    s.cap x (0,.head) = x (0,.head) := by
  rw [Ray.cap_at, ite_eq_left ⟨Fin.zero_le _,trivial⟩]

lemma cap_knot (s : Ray b.page) (x : Chit b.page K) :
    s.cap x (0,.knot) = x (0,.knot) := by
  rw [Ray.cap_at, ite_eq_left ⟨Fin.zero_le _,trivial⟩]

lemma cap_tick (s : Ray b.page) (x : Chit b.page K) :
    s.cap x (0,.tick) = x (0,.tick) := by
  rw [Ray.cap_at, ite_eq_left ⟨Fin.zero_le _,trivial⟩]

variable {c : a.Cell} {h : Bool} {x : Chit b.page K}

lemma address_of {x} (knot : x (0,.knot) = r.k) (tick : x (0,.tick) = r.T)
    (c : a.Cell) (h i) : address (leg c (sun r.t h) x i) = r.dest :=
  Prod.ext rfl (Prod.ext ((cap_knot ..).trans knot) ((cap_tick ..).trans tick))

lemma focus {x} (knot : x (0,.knot) = r.k) (tick : x (0,.tick) = r.T)
    (F : Batch a) (c h) :
    (r.mask F).focus c (sun r.t h) x = F.focus c (sun r.t h) x := by
  funext i
  rw [Batch.focus,Batch.focus,mask,piece,ite_eq_left (address_of knot tick c h i)]

lemma Pass.head_of (leg : r.Pass i (leg c (sun r.t h) x i)) :
    x (0,.head) = 1 ∨ x (0,.head) = -1 := by
  rw [← cap_head ((sun r.t h).hit i) x]
  exact leg.head

lemma sum_page (c : a.Cell) (t : Target b.page) (h : Bool) (x) :
    ∑ i, (leg c (sun t h) x i).page = (sun t h).invoice x := by
  have carry : (sun t h).carry x = 0 := by
    have none : (sun t h).copy? = Option.none := by rfl
    rw [Ask.carry,none]
    rfl
  rw [Ask.invoice_eq,carry,sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  set s := (sun t h).hit i
  change s.put (s.cap x) = s.put x
  funext q
  rw [Ray.put_apply,Ray.put_apply,(s.visible x).eq]

lemma sum_word [Wire] (c : a.Cell) (t : Target b.page) (h : Bool) {x}
    (dated : (sun t h).node.Dated x) :
    ∑ i, (leg c (sun t h) x i).word =
      (0, t.spoke (x (0,.knot)) (x (0,.tick)) (∑ g, x (0,.foil g))) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    change ∑ i, wire (a.lane c (.cut t)) (leg c (sun t h) x i).page = 0
    rw [← map_sum,sum_page]
    exact wire_eq_zero.mpr (Wire.law.rect_invoice ..)
  rw [Prod.snd_sum]
  change ∑ i, Slate.copy (leg c (sun t h) x i).page = _
  rw [← map_sum,sum_page]
  have own : ((sun t h).invoice x).Owned (.cut t) := by
    intro q hq
    rcases Wire.law.invoice_in _ _ _ hq with n | ⟨_,older⟩
    · rw [n]
    · change (Node.root _).prev? = _ at older
      rw [Node.prev_root] at older; cases older
  rw [Wire.law.copy_owned own]
  change Shear.receipt t (Slate.cut t ((sun t h).invoice x)) = _
  rw [Wire.law.cut_invoice,ite_eq_left rfl,dated.eq]
  rfl

lemma budget (e : Age) {F : Batch j.a} (good : F.Good j e)
    {k : Part → Stem j.a} (act : ∀ i, F i (k i) ≠ 0) (I : Finset Part) :
    RawBudget b.f j.g (e.showing j).program.raw (∑ i ∈ I, (k i).word).2 := by
  intro h
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Raw.zero
  | insert i _ hi ih =>
    rw [Finset.sum_insert hi]
    exact (((good i).call.fare (act i)).budget h).add ih

/-! ## Reflected play -/

instance : Neg (Route b) where
  neg r := ⟨r.t, -r.k, -r.T, neg_ne_zero.mpr r.ne, r.int_k.neg, r.int_T.neg⟩

lemma room_neg (r : Route b) (j : Jar b) (e : Age) :
    (-r).room j e = r.room j e := by
  change spa _ _ _ (-r.T / -r.k) = _
  rw [neg_div_neg_eq]
  rfl

lemma mask_pair (r : Route b) {F : Batch a} (h : F.Self) (i) :
    Kick.Pair (r.mask F i) ((-r).mask F i) := by
  intro c s x u l
  rw [mask,mask,piece,piece]
  have eq : address (c,s,-x) = (-r).dest ↔ address (c,s,x) = r.dest := by
    change (s.node.job,-x (0,.knot),-x (0,.tick)) = (.cut r.t, -r.k,-r.T) ↔
      (s.node.job,x (0,.knot),x (0,.tick)) = (_, r.k,r.T)
    simp only [Prod.mk.injEq, neg_inj]
  simp only [eq]
  split
  · exact h _ _ _ _ _ _
  · simp only [Pi.zero_apply,map_zero]

end Route

lemma focus_pair {F G : Batch a} (h : ∀ i, Kick.Pair (F i) (G i)) (c t x i) :
    Kick.Pair (F.focus c t x i) (G.focus c t (-x) i) := by
  intro c' s y u l
  rw [Batch.focus,Batch.focus,leg,leg]
  rw [map_neg, Pi.single_apply, Pi.single_apply]
  simp only [Prod.mk.injEq,neg_inj]
  split
  · exact h _ _ _ _ _ _
  · simp only [Pi.zero_apply,map_zero]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Sunray
