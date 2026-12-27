module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L.Horizon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.Slot

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L
open Common Hodge Filter SharedCat Patch
open scoped Pointwise NNReal

variable {p : Nat.Primes}
variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]


/-!
# Two-pin shift linear algebra

Given shift regularity on bare spaces, on box spaces of finite widths we have
joint-range and pullback laws. This keeps finite-depth estimates independent of any
completeness assertion.
-/

universe w
open Space

variable (M : Space C T)

def ran (d : Cut T) : AddSubgroup M := (M.shift d).toAddMonoidHom.range

variable {M}

theorem in_ran {x : M} {d} : x ∈ ran M d ↔ ∃ y, M.shift d y = x := Iff.rfl

theorem shift_ran (x : M) (d) : M.shift d x ∈ ran M d := ⟨_,rfl⟩

theorem ran_anti : Antitone (ran M) := by
  intro a b h x hx
  obtain ⟨y,rfl⟩ := in_ran.mp hx
  rw [← Cut.add_diff h, shift_add_apply]
  exact shift_ran ..

theorem ran_map {N : Space C T} (f : Map M N) {x d} (h : x ∈ ran M d) :
    f x ∈ ran N d := by
  obtain ⟨y,rfl⟩ := in_ran.mp h
  rw [f.map_shift]
  exact shift_ran ..

abbrev Pin (T : Type) [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] :=
  ℝ≥0 →+ Cut T

variable {u v : Pin T}

theorem pin_mono (u : Pin T) : Monotone u := by
  intro a b h
  obtain ⟨c,rfl⟩ := exists_add_of_le h
  rw [map_add]
  change (u a : T) ≤ ↑(u a) + ↑(u c)
  exact le_add_of_nonneg_right (u c).property

theorem cut_add {a b c d : Cut T} (h : a ≤ c) (k : b ≤ d) : a + b ≤ c + d := by
  change (a:T) + b ≤ ↑c + ↑d
  exact add_le_add h k

def Stops (M : Space C T) (u v : Pin T) : Prop :=
  ∀ ⦃x a b⦄, M.shift (u a) x ∈ ran M (v b) → x ∈ ran M (v b)

structure Solid (M : Space C T) (u v : Pin T) : Prop where
  fst : Stops M u v
  snd : Stops M v u

theorem stops_of_slot (h : ∀ a b, ∃ (Y : Space C T) (f : Map M Y),
    IsSlot [v b] f ∧ Function.Injective (Y.shift (u a))) : Stops M u v := by
  intro x a b hx
  obtain ⟨Y,f,q,inj⟩ := h a b
  rw [in_ran,← q.ker_singleton] at hx ⊢
  apply inj
  rwa [← f.map_shift,map_zero]

private theorem Stops.pull (h : Stops M u v) {x a b c}
    (hx : M.shift (u c) x ∈ ran M (u (a+c)) ⊔ ran M (v b)) :
    x ∈ ran M (u a) ⊔ ran M (v b) := by
  obtain ⟨y,hy,z,hz,e⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨w,rfl⟩ := in_ran.mp hy
  rw [add_comm a c,map_add,shift_add_apply] at e
  refine AddSubgroup.mem_sup.mpr ⟨_, shift_ran w _, _, h (a := c) ?_, add_sub_cancel _ _⟩
  rwa [map_sub,← e,add_sub_cancel_left]

structure Fenced (M : Space C T) (u v : Pin T) (w : ℝ≥0) : Prop where
  joint (a b) : ran M (u a) ⊓ ran M (v b) ≤ ran M (u a + v b)
  pull {x a b c d} (ha : a + c ≤ w) (hb : b + d ≤ w)
    (h : M.shift (u c + v d) x ∈ ran M (u (a+c)) ⊔ ran M (v (b+d))) :
    x ∈ ran M (u a) ⊔ ran M (v b)

variable {N : Space C T} {f : Map M N} {w : ℝ≥0}

theorem ker_box (q : IsSlot [u w, v w] f) {x} :
    f x = 0 ↔ x ∈ ran M (u w) ⊔ ran M (v w) := by
  simp only [q.ker, mem_rel_cons, mem_rel_nil, AddSubgroup.mem_sup, in_ran]
  simp

theorem sup_map (f : Map M N) {a b x} (h : x ∈ ran M a ⊔ ran M b) :
    f x ∈ ran N a ⊔ ran N b := by
  obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp h
  rw [map_add]
  exact AddSubgroup.add_mem_sup (ran_map f hy) (ran_map f hz)

private theorem ran_lift (h : Function.Surjective f) {x d} (hx : x ∈ ran N d) :
    ∃ y ∈ ran M d, f y = x := by
  obtain ⟨s,rfl⟩ := in_ran.mp hx
  obtain ⟨r,rfl⟩ := h s
  exact ⟨_,shift_ran r d,f.map_shift ..⟩

private theorem sup_pull (q : IsSlot [u w, v w] f) {x a b} (ha : a ≤ w) (hb : b ≤ w)
    (hx : f x ∈ ran N (u a) ⊔ ran N (v b)) :
    x ∈ ran M (u a) ⊔ ran M (v b) := by
  obtain ⟨y,hy,z,hz,e⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨s,hs,rfl⟩ := ran_lift q.surjective hy
  obtain ⟨t,ht,rfl⟩ := ran_lift q.surjective hz
  have eq : f (x - (s+t)) = 0 := by rw [map_sub,map_add,e,sub_self]
  rw [← sub_add_cancel x (s+t)]
  exact AddSubgroup.add_mem _
    (sup_le_sup (ran_anti (pin_mono u ha)) (ran_anti (pin_mono v hb)) ((ker_box q).mp eq))
    (AddSubgroup.add_mem_sup hs ht)

private theorem zero_if {x a b} (e : M.shift b = 0) (h : b ≤ a) (hx : x ∈ ran M a) :
    x = 0 := by
  obtain ⟨y,rfl⟩ := in_ran.mp (ran_anti h hx)
  simp [e]

theorem Solid.fenced (reg : Solid M u v) (q : IsSlot [u w, v w] f) :
    Fenced N u v w where
  pull {x a b c d} ha hb h := by
    obtain ⟨y,rfl⟩ := q.surjective x
    rw [← f.map_shift] at h
    have hh := sup_pull q ha hb h
    rw [shift_add_apply] at hh
    have h1 := reg.fst.pull hh
    rw [sup_comm] at h1 ⊢
    exact sup_map f (reg.snd.pull h1)
  joint a b := by
    rintro x ⟨hx,hy⟩
    rcases le_total w a with h|h
    · rw [zero_if (q.shift (by simp)) (pin_mono u h) hx]
      exact AddSubgroup.zero_mem _
    rcases le_total w b with k|k
    · rw [zero_if (q.shift (by simp)) (pin_mono v k) hy]
      exact AddSubgroup.zero_mem _
    obtain ⟨s,hs,es⟩ := ran_lift q.surjective hx
    obtain ⟨t,ht,et⟩ := ran_lift q.surjective hy
    obtain ⟨y,hy',z,hz',e⟩ := AddSubgroup.mem_sup.mp <|
      (ker_box q).mp (show f (s-t) = 0 by rw [map_sub, es, et, sub_self])
    have ey := (ker_box q).mpr (AddSubgroup.mem_sup_left hy')
    have hs' := AddSubgroup.sub_mem _ hs (ran_anti (pin_mono u h) hy')
    have ht' : s-y ∈ ran M (v b) := by
      rw [show s-y = t+z by rw [← sub_add_cancel s t, ← e]; abel]
      exact AddSubgroup.add_mem _ ht (ran_anti (pin_mono v k) hz')
    rw [show x = f (s-y) by rw [map_sub, es, ey, sub_zero]]
    apply ran_map
    obtain ⟨r,er⟩ := in_ran.mp hs'
    rw [← er] at ht' ⊢
    obtain ⟨z,rfl⟩ := in_ran.mp (reg.fst ht')
    exact ⟨z,shift_add_apply ..⟩

/-! Cells on event blocks of finite boxes. -/

open R

/-- Conversion factors. -/
structure Scale where
  x : ℝ
  y : ℝ
  xpos : 0 < x
  ypos : 0 < y

def cut (n : ℝ≥0) (q d : ℝ) := ((n:ℝ) + q*d).toNNReal

/-- Box of width `width`, centered at depth `n`, with two-axis action and event. -/
structure Frame (p : Nat.Primes) (C : Type) [Preorder C] (u v : Pin T) (q : Scale) where
  n : ℝ≥0
  width : ℝ≥0
  space : Space.{w} C T
  fenced : Fenced space u v width
  act : Ax p →+* Map space space
  P : Map space space
  idem (x) : P (P x) = P x
  comm (z) (x) : P (act z x) = act z (P x)

namespace Frame

variable {q : Scale} (F : Frame p C u v q)

def cx := cut F.n q.x
def cy := cut F.n q.y

def both (a b : ℝ) := u (F.cx a) + v (F.cy b)

@[instance_reducible] def mod : Module (Ax p) F.space where
  smul z x := F.act z x
  one_smul x := by change F.act 1 x = _; simp
  mul_smul z w x := by change F.act (z*w) x = _; rw [map_mul]; rfl
  smul_zero z := map_zero (F.act z)
  smul_add z _ _ := map_add (F.act z) _ _
  add_smul z w x := by change F.act (z+w) x = _; rw [map_add]; rfl
  zero_smul x := by change F.act 0 x = _; simp

def stripe (d : Cut T) : letI := F.mod; Submodule (Ax p) F.space :=
  letI := F.mod
  { (ran F.space d).comap F.P.toAddMonoidHom with
    smul_mem' := by
      intro z x hx
      change F.P (F.act z x) ∈ ran ..
      rw [F.comm]
      exact ran_map _ hx }

theorem cut_mono {n : ℝ≥0} {q} (h : 0 < q) : Monotone (cut n q) :=
  fun _ _ hh => Real.toNNReal_le_toNNReal (by gcongr)

@[instance_reducible] def cell : Cell p where
  M := F.space
  module := F.mod
  xt a := F.stripe (u (F.cx a))
  yt b := F.stripe (v (F.cy b))
  xanti _ _ h _ hx := ran_anti (pin_mono u (cut_mono q.xpos h)) hx
  yanti _ _ h _ hx := ran_anti (pin_mono v (cut_mono q.ypos h)) hx

variable {a b : ℝ} {x : F.cell.M}

theorem memL : x ∈ F.cell.L a b ↔ F.P x ∈ ran F.space (F.both a b) := by
  refine ⟨fun h => F.fenced.joint _ _ h, fun h => ?_⟩
  obtain ⟨y,hy⟩ := in_ran.mp h
  rw [both,shift_add_apply] at hy
  refine ⟨⟨_,hy⟩, ?_⟩
  rw [shift_comm] at hy
  exact ⟨_,hy⟩

theorem toL (hx : x ∈ ran F.space (F.both a b)) : x ∈ F.cell.L a b :=
  F.memL.mpr (ran_map F.P hx)

theorem memE : x ∈ F.cell.E a ↔
    F.P x ∈ ran F.space (u (F.cx a)) ⊔ ran F.space (v (F.cy a)) := by
  constructor
  · intro h
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
    change F.P (_ + _) ∈ _
    rw [map_add]
    exact AddSubgroup.add_mem_sup hy hz
  · intro h
    obtain ⟨y,hy,z,hz,e⟩ := AddSubgroup.mem_sup.mp h
    refine Submodule.mem_sup.mpr ⟨y,ran_map F.P hy,_,?_,add_sub_cancel _ _⟩
    change F.P (_ - _) ∈ ran ..
    rw [map_sub,← F.idem x,← e,map_add,add_sub_cancel_left]
    exact ran_map _ hz

/-- Scalar upper bound in both composition orders. -/
structure Spans (z : Ax p) (d : Cut T) : Prop where
  lift (x : F.space) : ∃ y, F.act z y = F.space.shift d (F.P x)
  pull : ∃ g : Map F.space F.space, ∀ x, g (F.act z (F.P x)) = F.space.shift d (F.P x)

variable {a' b' : ℝ} {z : Ax p} {d : Cut T}

theorem push (h : ∀ x, F.act z (F.P x) ∈ ran F.space d)
    (le : F.both a' b' ≤ F.both a b + d) :
    z • F.cell.L a b ≤ F.cell.L a' b' := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := in_image.mp hx
  obtain ⟨t,ht⟩ := in_ran.mp (F.memL.mp hy)
  rw [F.memL]
  apply ran_anti le
  obtain ⟨w,hw⟩ := in_ran.mp (h t)
  refine in_ran.mpr ⟨w,?_⟩
  change _ = F.P (F.act z y)
  rw [shift_add_apply,hw, ← Map.map_shift, ← Map.map_shift,ht,F.idem,F.comm]

theorem lift (h : F.Spans z d) (le : F.both a b + d ≤ F.both a' b') (D : ℝ) :
    F.cell.L a' b' ≤ z • F.cell.L a b ⊔ F.cell.E D := by
  intro x hx
  obtain ⟨t,ht⟩ := in_ran.mp (ran_anti le (F.memL.mp hx))
  obtain ⟨y,hy⟩ := h.lift t
  have e : F.act z (F.space.shift (F.both a b) y) = F.P x := by
    rw [Map.map_shift,hy,← shift_add_apply,← Map.map_shift,ht,F.idem]
  refine Submodule.mem_sup.mpr ⟨F.P x,
    in_image.mpr ⟨_,F.toL (shift_ran ..),e⟩, _, F.memE.mpr ?_, add_sub_cancel _ _⟩
  change F.P (_ - _) ∈ _
  rw [map_sub,F.idem,sub_self]
  exact AddSubgroup.zero_mem _

theorem pull {s t} (h : F.Spans z d) (dd : d ≤ u s + v t)
    (ha : F.cx a + s ≤ F.cx b) (hb : F.cy a + t ≤ F.cy b)
    (hxw : F.cx b ≤ F.width) (hyw : F.cy b ≤ F.width)
    (hx : z • x ∈ F.cell.E b) : x ∈ F.cell.E a := by
  obtain ⟨g,hg⟩ := h.pull
  rw [F.memE] at hx ⊢
  change F.P (F.act z x) ∈ _ at hx
  rw [F.comm] at hx
  apply F.fenced.pull (ha.trans hxw) (hb.trans hyw)
  apply sup_le_sup (ran_anti (pin_mono u ha)) (ran_anti (pin_mono v hb))
  rw [← Cut.diff_add dd,shift_add_apply,← hg]
  exact sup_map _ (sup_map g hx)

theorem Spans.mono {F : Frame p C u v q} (h : F.Spans z d) {e} (le : d ≤ e) :
    F.Spans z e where
  lift x := by
    obtain ⟨y,hy⟩ := h.lift x
    rw [← Cut.diff_add le,shift_add_apply]
    exact ⟨_, by rw [← hy, ← Map.map_shift]⟩
  pull := by
    obtain ⟨g,hg⟩ := h.pull
    rw [← Cut.diff_add le]
    exact ⟨F.space.shift _ * g, fun x => by rw [shift_add_apply,Map.mul_apply,hg]⟩

theorem both_zero : F.both 0 0 = u F.n + v F.n := by
  simp [both,cx,cy,cut]

end Frame

/-! Strict duration estimates suffice to build Stable families. -/

variable {ι : Type*} {l : Filter ι} {q : Scale}

structure Wide (l : Filter ι) (F : ι → Frame p C u v q) : Prop where
  high : Tendsto (fun i => ((F i).n:ℝ)) l atTop
  late : ∀ c : ℝ, ∀ᶠ i in l, ((F i).n:ℝ) + c ≤ (F i).width

structure Bounds (l : Filter ι) (F : ι → Frame p C u v q)
    (z : Ax p) (r h : ℝ) : Prop where
  lower : ∀ s t : ℝ≥0, (s = 0 ∨ s < q.x*r) → (t = 0 ∨ t < q.y*h) →
    ∀ᶠ i in l, ∀ x, (F i).act z ((F i).P x) ∈ ran (F i).space (u s + v t)
  upper : ∀ s t : ℝ≥0, q.x*r < s → q.y*h < t →
    ∀ᶠ i in l, (F i).Spans z (u s + v t)

variable {F : ι → Frame p C u v q} {z : Ax p} {r h : ℝ}

theorem Wide.form (W : Wide l F) (a b : ℝ) :
    ∀ᶠ i in l,
      ((F i).cx a:ℝ) = (F i).n + q.x*a ∧ ((F i).cy b:ℝ) = (F i).n + q.y*b := by
  filter_upwards [W.high.eventually (eventually_ge_atTop (-(q.x*a))),
    W.high.eventually (eventually_ge_atTop (-(q.y*b)))] with i hi ki
  exact ⟨Real.coe_toNNReal _ (by linarith),Real.coe_toNNReal _ (by linarith)⟩

theorem Wide.fits (W : Wide l F) (a b : ℝ) :
    ∀ᶠ i in l, (F i).cx a ≤ (F i).width ∧ (F i).cy b ≤ (F i).width := by
  filter_upwards [W.form a b, W.late (q.x*a), W.late (q.y*b)] with i hi ki gi
  rw [← NNReal.coe_le_coe,← NNReal.coe_le_coe (r₁ := (F i).cy b),hi.1,hi.2]
  exact ⟨ki,gi⟩

private theorem below {a c q : ℝ} (hq : 0 < q) (hc : c < a+r) :
    ∃ s : ℝ≥0, (s = 0 ∨ s < q*r) ∧ q*c ≤ q*a + s := by
  rcases le_or_gt c a with h|h
  · exact ⟨0,.inl rfl,by simpa using mul_le_mul_of_nonneg_left h hq.le⟩
  · have l : q*c - q*a < q*r := by nlinarith
    exact ⟨⟨q*c-q*a,by nlinarith⟩, .inr l,le_of_eq (add_sub_cancel _ _).symm⟩

private theorem above {a c q : ℝ} (hq : 0 < q) (hr : 0 ≤ r) (hc : a+r < c) :
    ∃ s : ℝ≥0, q*r < s ∧ q*a + s ≤ q*c := by
  have l : q*r < q*c - q*a := by nlinarith
  exact ⟨⟨q*c-q*a, by nlinarith⟩, l, le_of_eq (add_sub_cancel _ _)⟩

private theorem Bounds.span (H : Bounds l F z r h) (W : Wide l F)
    (hr : 0 ≤ r) (hh : 0 ≤ h) {a b c d} (hc : a+r < c) (hd : b+h < d) :
    ∀ᶠ i in l, ∃ s t, (F i).Spans z (u s + v t) ∧
      (F i).cx a + s ≤ (F i).cx c ∧ (F i).cy b + t ≤ (F i).cy d := by
  obtain ⟨s,hs,es⟩ := above q.xpos hr hc
  obtain ⟨t,ht,et⟩ := above q.ypos hh hd
  filter_upwards [H.upper s t hs ht,W.form a b,W.form c d] with i hi hab hcd
  refine ⟨s,t,hi,?_,?_⟩
  · rwa [← NNReal.coe_le_coe,NNReal.coe_add,hab.1,hcd.1,add_assoc,add_le_add_iff_left]
  · rwa [← NNReal.coe_le_coe,NNReal.coe_add,hab.2,hcd.2,add_assoc,add_le_add_iff_left]

theorem Bounds.translation (H : Bounds l F z r h) (W : Wide l F) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    Translation l (fun i => (F i).cell) z r h where
  push {a b c d} hc hd := by
    obtain ⟨s,hs,es⟩ := below q.xpos hc
    obtain ⟨t,ht,et⟩ := below q.ypos hd
    filter_upwards [H.lower s t hs ht,W.form a b,W.form c d] with i hi hab hcd
    apply (F i).push hi
    unfold Frame.both
    rw [add_add_add_comm,← map_add, ← map_add]
    refine cut_add (pin_mono u ?_) (pin_mono v ?_)
    · rwa [← NNReal.coe_le_coe,NNReal.coe_add,hab.1,hcd.1,add_assoc,add_le_add_iff_left]
    · rwa [← NNReal.coe_le_coe,NNReal.coe_add,hab.2,hcd.2,add_assoc,add_le_add_iff_left]
  lift hc hd D := by
    filter_upwards [H.span W hr hh hc hd] with i hi
    obtain ⟨s,t,hs,es,et⟩ := hi
    apply (F i).lift hs _ D
    unfold Frame.both
    rw [add_add_add_comm,← map_add, ← map_add]
    exact cut_add (pin_mono u es) (pin_mono v et)
  pull D := by
    obtain ⟨e,he⟩ := exists_gt (max (D+r) (D+h))
    rw [max_lt_iff] at he
    use e
    filter_upwards [H.span W hr hh he.1 he.2,W.fits e e] with i hi ki x hx
    obtain ⟨_,_,hs,es,et⟩ := hi
    exact (F i).pull hs le_rfl es et ki.1 ki.2 hx

/-- Back-project a central vanishing estimate to fixed widths. -/
theorem Wide.detect (W : Wide l F) (s : ℝ≥0) :
    ∃ d, ∀ᶠ i in l, ∀ x, (F i).space.shift (u (F i).n + v (F i).n) x ∈ (F i).cell.E d →
      (F i).P x ∈ ran (F i).space (u s) ⊔ ran (F i).space (v s) := by
  obtain ⟨d,hd⟩ := exists_gt (max (s/q.x) (s/q.y))
  rw [max_lt_iff,div_lt_iff₀' q.xpos,div_lt_iff₀' q.ypos] at hd
  use d
  filter_upwards [W.form d d,W.fits d d] with i hi ki x hx
  have a : s + (F i).n ≤ (F i).cx d := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,hi.1]
    linarith [hd.1]
  have b : s + (F i).n ≤ (F i).cy d := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,hi.2]
    linarith [hd.2]
  rw [(F i).memE,Map.map_shift] at hx
  exact (F i).fenced.pull (a.trans ki.1) (b.trans ki.2)
    (sup_le_sup (ran_anti (pin_mono u a)) (ran_anti (pin_mono v b)) hx)


/-! Passing propagation through pair blocks. -/
section

variable {q' : Scale} (A : Frame p C u v q) (B : Frame p C u v q')
  (f : A.space →+ B.space)

/-- Take the event block. -/
def block : A.cell.M →+ B.cell.M :=
  B.P.toAddMonoidHom.comp (f.comp A.P.toAddMonoidHom)

variable {A B f}

def Pass (f : M →+ N) (s t : Cut T) : Prop :=
  ∀ x ∈ ran M s, f x ∈ ran N t

theorem Pass.stripe {s t} (h : Pass f s t) :
    ∀ x ∈ A.stripe s, block A B f x ∈ B.stripe t := by
  intro x hx
  change B.P (B.P (f (A.P x))) ∈ ran ..
  rw [B.idem]
  exact ran_map _ (h _ hx)

/-- Auxiliary shifts `s,t` (from seams) interpolating between two scalars. -/
theorem Pass.via {a b c d s t} (h : Pass f (A.both a b + s) (B.both c d + t)) {z w}
    (left : ∀ x, A.P (A.act z x) ∈ ran A.space s)
    (right : ∀ y, ∃ x, B.act w x = B.P (B.space.shift t y)) :
    ∀ x ∈ A.cell.L a b, block A B f (z • x) ∈ w • B.cell.L c d := by
  intro x hx
  obtain ⟨r,hr⟩ := in_ran.mp (A.memL.mp hx)
  obtain ⟨v,hv⟩ := in_ran.mp (left r)
  have h0 : A.P (A.act z x) ∈ ran A.space (A.both a b + s) := by
    refine in_ran.mpr ⟨v,?_⟩
    rw [shift_add_apply,hv,A.comm, ← Map.map_shift, ← Map.map_shift,hr,A.idem,A.comm]
  obtain ⟨y,hy⟩ := in_ran.mp (h _ h0)
  obtain ⟨t,ht⟩ := right y
  refine in_image.mpr ⟨_,B.toL (shift_ran t _),?_⟩
  change B.act w (B.space.shift _ _) = B.P (f (A.P (A.act z x)))
  rw [← hy,Map.map_shift,ht,shift_add_apply,← B.P.map_shift]

theorem central {g : A.space →+ B.space}
    (through : ∀ x, f (A.space.shift (u A.n + v A.n) x) =
      B.space.shift (u B.n + v B.n) (g x))
    {z w : Ax p} {d}
    (h : ∀ x ∈ A.cell.L 0 0, block A B f (z • x) - w • block A B f x ∈ B.cell.E d)
    {s} (detect : ∀ x, B.space.shift (u B.n + v B.n) x ∈ B.cell.E d →
      B.P x ∈ ran B.space (u s) ⊔ ran B.space (v s)) (x : A.space) :
    B.P (g (A.P (A.act z x))) - B.act w (B.P (g (A.P x))) ∈
      ran B.space (u s) ⊔ ran B.space (v s) := by
  have hh := h _ (A.toL (shift_ran x _))
  change B.P (f (A.P (A.act z (A.space.shift _ x)))) -
    B.act w (B.P (f (A.P (A.space.shift _ x)))) ∈ _ at hh
  rw [A.both_zero] at hh
  simp only [A.P.map_shift,(A.act z).map_shift,through,B.P.map_shift,
    (B.act w).map_shift,← map_sub (B.space.shift _)] at hh
  simpa only [map_sub,B.comm,B.idem] using detect _ hh

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L
