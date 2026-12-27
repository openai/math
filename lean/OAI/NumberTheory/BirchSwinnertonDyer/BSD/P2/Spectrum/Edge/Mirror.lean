module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Purchase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Pattern

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

variable {Op : Type v} [Ring Op] [Algebra ℚ Op]
variable {M : Arena Op} {D : Market Op d}

open Ops Space Layer
variable {X : Space M D} {Y : Layer X}


/-!
# Turning a corner

Half-page reflection steps, tripod composition and transport of
annihilation in residue.
-/

variable {P Q : Page d} {x y z : X.A} {u v : Dir d} {a b c : ℝ}
-- (Page variables here, not presentations.)

def Share (P Q : Page d) (u v : Dir d) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ →
    P.place (Dir.r.w + δ • u.w) = Q.place (Dir.r.w + δ • v.w)

omit [Fintype d] in
theorem Share.symm (h : Share P Q u v) : Share Q P v u :=
  fun δ hd => (h δ hd).symm

def Off (P Q : Page d) (i : d) : Prop :=
  ∀ j, j ≠ i → P.pos j = Q.pos j ∧ P.neg j = Q.neg j

variable {i : d}

omit [Fintype d] in
theorem Off.share (h : Off P Q i) (hu : u.w.2 i = 0) : Share P Q u u := by
  intro δ _
  refine Prod.ext rfl ?_
  funext j
  by_cases he : j = i
  · subst j
    simp [Page.place,Dir.r,hu]
  · obtain ⟨hp,hn⟩ := h j he
    simp [Page.place,hp,hn]

omit [Fintype d] in
theorem ray_plus {t : ℝ} (h : P.pos i = Q.pos i) :
    Share P Q (ray i t) (ray i t) := by
  intro δ hd
  refine Prod.ext rfl ?_
  funext j
  by_cases he : j = i
  · subst j
    simp [Page.place,ray,Dir.coord,Dir.r,hd,h]
  · simp [Page.place,ray,Dir.coord,Dir.r,he]

omit [Fintype d] in
theorem ray_flip {t : ℝ} (h : P.pos i = Q.neg i) :
    Share P Q (ray i t) (-ray i (-t)) := by
  intro δ hd
  refine Prod.ext ?_ ?_
  · simp [Page.place,ray,Dir.coord]
  funext j
  by_cases he : j = i
  · subst j
    rcases hd.eq_or_lt with h0 | hp
    · simp [Page.place,ray,Dir.r,← h0]
    simp [Page.place,ray,Dir.coord,Dir.r,hp.not_ge,hd,h]
  · simp [Page.place,ray,Dir.coord,Dir.r,he]

/-! ## Following a projection -/

/-- Forward transfer through projection(s), including annihilators
of bounded multipliers after arbitrarily cheap strip payments. -/
structure Follow (x y : X.A) : Prop where
  v {Y : Layer X} {c a} : Y.V c x a → Y.V c y a
  kill : Light (fun Y => ∀ c, 1 ≤ c → Y.V c x 0 → ∀ z, Y.Firm c z →
    Y.High c (z*x) → Y.High c (z*y))

theorem Follow.trans (h : Follow x y) (g : Follow y z) : Follow x z := by
  refine ⟨fun hv => g.v (h.v hv),(h.kill.and g.kill).imp ?_⟩
  rintro _ ⟨h1,h2⟩ c hc hv w hw hk
  exact h2 c hc (h.v hv) w hw (h1 c hc hv w hw hk)

theorem follow (ha : X.aug x = 0) (Q : Page d) (u : Dir d) (s : ℝ) :
    Follow x (X.proj Q ⟨u,s⟩ x) := by
  let p := X.proj Q ⟨u,s⟩ x
  refine ⟨fun hv => hv.proj _ _,(light_slot ha Q u s 1).imp ?_⟩
  rintro Y ⟨r,hr,h⟩ c hc hv z hz hk
  let e := slot X Q u r s x
  have he : Y.High c e := ⟨1,zero_lt_one,h.slope hc⟩
  have hl : X.Conf Q (p-e) ⟨u,r⟩ := by
    convert conf_rest (P := Q) (C := ⟨-u,-r⟩) (x := p) using 1
    · rfl
    · apply Cut.ext <;> simp
  have hp : Y.V c p 0 := hv.proj _ _
  have hk' : Y.High c (z * ((p-e)+(x-p))) := by
    rw [show z * ((p-e)+(x-p)) = z*x-e*z by ring]
    exact hk.sub (he.mul hz.v)
  have hh := ((hz Q u).gap (hp.sub he.ge) (hv.sub hp) hl conf_rest hr hk').2
  show Y.High c (z*p)
  rw [mul_sub] at hh
  simpa using hk.sub hh

structure Link (x y : X.A) : Prop where
  go : Follow x y
  back : Follow y x

theorem Link.trans (h : Link x y) (g : Link y z) : Link x z :=
  ⟨h.go.trans g.go, g.back.trans h.back⟩

/-! ## Changing a single tripod -/

variable {θ : ℝ}

/-- Project to the new lower slope bound. -/
def turn (Q : Page d) (i : d) (l : ℝ) (x : X.A) :=
  X.proj Q ⟨-ray i l,0⟩ x

theorem Slope.flip (h : Slope P i θ c x)
    (hp : P.pos i = Q.neg i) (hn : Q.pos i = P.neg i) :
    Slope Q i θ (-c) x := by
  refine ⟨h.lo.shared ?_,?_⟩
  · rw [show c-θ = -(-c+θ) by ring]
    exact (ray_flip hn).symm
  · rw [show -c-θ = -(c+θ) by ring]
    exact h.hi.shared (ray_flip hp)

theorem Slope.turn (h : Slope P i θ c x) (hp : P.pos i = Q.pos i) :
    Slope Q i θ c (Edge.turn Q i (c-θ) x) :=
  ⟨(h.hi.shared (ray_plus hp)).proj _,conf_proj⟩

/-- Turning back recovers exactly. -/
theorem recover (ha : X.aug x = 0) {l} (hx : X.Conf P x ⟨-ray i l,0⟩)
    (hp : P.pos i = Q.pos i) :
    turn P i l (turn Q i l x) = x := by
  let C : Cut d := ⟨-ray i l,0⟩
  let w := x-X.proj Q C x
  have aw : X.aug w = 0 := by unfold w; rw [map_sub,proj_pos ha,ha,sub_self]
  have hw : X.Conf Q w ⟨ray i l,0⟩ := by
    rw [show (⟨ray i l,0⟩ : Cut d) = -C by ext <;> simp [C]]
    exact conf_rest
  have hw' : X.Conf P w ⟨- -ray i l,-0⟩ := by
    simpa using hw.shared (ray_plus hp.symm)
  have h := hw'.kill_le aw le_rfl
  unfold w at h
  rw [map_sub,hx.fix,sub_eq_zero] at h
  exact h.symm

theorem Slope.link (h : Slope P i θ c x) (ha : X.aug x = 0)
    (hp : P.pos i = Q.pos i) : Link x (Edge.turn Q i (c-θ) x) := by
  refine ⟨follow ha _ _ _,?_⟩
  conv => rhs; rw [← recover ha h.lo hp]
  exact follow (proj_pos ha) _ _ _

theorem Space.Conf.turned (h : X.Conf P x ⟨u,a⟩) (ho : Off P Q i)
    (hu : u.w.2 i = 0) {l} : X.Conf P (turn Q i l x) ⟨u,a⟩ :=
  ((h.shared (ho.share hu)).proj _).shared (ho.share hu).symm

/-- Page differing from the main one only in tripod i. -/
def branch (i : d) (A B : Fin 3) (h : A ≠ B := by decide) : Page d where
  pos j := if j = i then A else 0
  neg j := if j = i then B else 1
  ne := by intro; split; exact h; decide

omit [Fintype d] in
lemma off_branch {A B h} : Off mainPage (branch i A B h) i :=
  fun _ he => by simp [mainPage,branch,he]

def mirror (θ : ℝ) (i : d) (x : X.A) :=
  turn (branch i 1 0) i (1-θ) <|
    turn (branch i 2 1) i (-1-θ) <|
      turn (branch i 0 2) i (1-θ) x

theorem reflected (h : Slope mainPage i θ 1 x) (ha : X.aug x = 0) :
    Slope mainPage i θ (-1) (mirror θ i x) ∧ Link x (mirror θ i x) := by
  have hp : mainPage.pos i = (branch i 0 2).pos i := by simp [mainPage,branch]
  have h1 := (h.turn hp).flip (Q := branch i 2 0) (by simp [branch]) (by simp [branch])
  have hq : (branch i 2 0).pos i = (branch i 2 1).pos i := by simp [branch]
  have h2 := (h1.turn hq).flip (Q := branch i 1 2) (by simp [branch]) (by simp [branch])
  rw [neg_neg] at h2
  have hr : (branch i 1 2).pos i = (branch i 1 0).pos i := by simp [branch]
  exact ⟨(h2.turn hr).flip (by simp [mainPage,branch]) (by simp [mainPage,branch]),
    (h.link ha hp).trans ((h1.link (proj_pos ha) hq).trans
      (h2.link (proj_pos (proj_pos ha)) hr))⟩

theorem mirror_aug (ha : X.aug x = 0) : X.aug (mirror θ i x) = 0 :=
  proj_pos (proj_pos (proj_pos ha))

theorem Space.Conf.mirror (h : X.Conf mainPage x ⟨u,a⟩) (hu : u.w.2 i = 0) :
    X.Conf mainPage (Edge.mirror θ i x) ⟨u,a⟩ :=
  ((h.turned off_branch hu).turned off_branch hu).turned off_branch hu

theorem Patch.mirror {r} (h : Patch r θ none x) (ha : X.aug x = 0) (i : d) :
    Patch r θ (some i) (Edge.mirror θ i x) ∧ Link x (Edge.mirror θ i x) := by
  have hi : Slope mainPage i θ 1 x := by simpa [center] using h.slope i
  obtain ⟨hs,hl⟩ := reflected hi ha
  refine ⟨⟨⟨h.radial.below.mirror (by simp [Dir.r]),
    h.radial.above.mirror (by simp [Dir.r])⟩,fun j => ?_⟩,hl⟩
  by_cases he : i = j
  · subst j; simpa [center]
  rw [show center (some i) j = center none j by simp [center,he]]
  exact ⟨(h.slope j).hi.mirror (by simp [ray,Dir.coord,Dir.r,he]),
    (h.slope j).lo.mirror (by simp [ray,Dir.coord,Dir.r,he])⟩

/-! ## Separation of sums -/

variable {I : Type*} {w : Finset I} {f : I → X.A} {j : I}

/-- Touching intervals suffice to isolate a summand of positive
order from the whole sum of positive order. -/
theorem Span.isolate (hj : j ∈ w) (hs : Span P u (f j) a b)
    (ha : ∀ i ∈ w, X.aug (f i) = 0)
    (hg : ∀ i ∈ w, i ≠ j →
      X.Conf P (f i) ⟨u,a⟩ ∨ X.Conf P (f i) ⟨-u,-b⟩)
    (hv : Y.High c (∑ i ∈ w, f i)) :
    Y.High c (f j) := by
  have h := (hv.proj P ⟨u,b⟩).proj P ⟨-u,-a⟩
  rw [map_sum,map_sum,Finset.sum_eq_single_of_mem j hj,hs.below.fix,hs.above.fix] at h
  · exact h
  intro i hi he
  rcases hg i hi he with hl|hr
  · rw [proj_comm]
    have hl' : X.Conf P (f i) ⟨- -u,- -a⟩ := by simpa
    rw [hl'.kill_le (ha i hi) le_rfl,map_zero]
  · rw [hr.kill_le (ha i hi) le_rfl,map_zero]

theorem kill_split (p : I → Prop) [DecidablePred p]
    (hv : ∀ i ∈ w, Y.V c (f i) 0)
    (hl : ∀ i ∈ w, p i → X.Conf P (f i) ⟨u,a⟩)
    (hr : ∀ i ∈ w, ¬ p i → X.Conf P (f i) ⟨-u,-b⟩) (hg : a < b)
    (hz : Y.Firm c z) (hk : Y.High c (z * ∑ i ∈ w, f i)) :
    Y.High c (z * ∑ i ∈ w.filter p, f i) ∧
    Y.High c (z * ∑ i ∈ w.filter (¬p ·), f i) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ p] at hk
  apply (hz P u).gap (v_sum fun i hi => hv i (Finset.mem_filter.mp hi).1)
    (v_sum fun i hi => hv i (Finset.mem_filter.mp hi).1) _ _ hg hk
  · exact conf_sum (fun i hi => hl i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  · exact conf_sum (fun i hi => hr i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)

/-- Isolate one level on a grid axis. -/
theorem kill_grid {σ} (hs : 0 < σ) (hp : 0 < θ)
    (m : I → ℝ) (hg : ∀ i k, m i < m k → m i + 100*θ ≤ m k)
    (hb : ∀ i, Span P u (f i) ((m i-20*θ)*σ) ((m i+20*θ)*σ))
    (hv : ∀ i, Y.V c (f i) 0)
    (hz : Y.Firm c z) (hk : Y.High c (z * ∑ i ∈ w, f i))
    (j : I) :
    Y.High c (z * ∑ i ∈ w.filter (m · = m j), f i) := by
  have lo := (kill_split (P := P) (u := u)
    (a := (m j - 80*θ)*σ) (b := (m j - 20*θ)*σ)
    (m · < m j) (fun i _ => hv i)
    (fun i _ h => (hb i).below.mono (by gcongr; linarith [hg i j h]))
    (fun i _ h => (hb i).above.mono (by gcongr; exact not_lt.mp h))
    (by gcongr; norm_num) hz hk).2
  have he : ((w.filter fun i => ¬ m i < m j).filter (m · ≤ m j)) =
      w.filter (m · = m j) := by
    ext
    simp [and_assoc,le_antisymm_iff]
    tauto
  rw [← he]
  exact (kill_split (P := P) (u := u)
    (a := (m j + 20*θ)*σ) (b := (m j + 80*θ)*σ)
    _ (fun i _ => hv i)
    (fun i _ h => (hb i).below.mono (by gcongr))
    (fun i _ h => (hb i).above.mono (by gcongr; linarith [hg j i (not_le.mp h)]))
    (by gcongr; norm_num) hz lo).1

variable {S : Shifts d} {p : Test S} {W : Window d} {η} {T : Tiles p W η}
    {ε : ℝ} {n : ℕ}

theorem Pattern.kill_tagged [Nonempty d] (g : Pattern T ε n) {o}
    {f : T.I → X.A} (ht : ∀ j, g.Tag o j (f j))
    (hv : ∀ j, Y.V c (f j) 0)
    (hz : Y.Firm c z) (hk : Y.High c (z * ∑ j, f j)) (j : T.I) :
    Y.High c (z * f j) := by
  have h := kill_grid g.sp T.pos T.s T.sgap (fun j => (ht j).rad) hv hz hk j
  have ht' (i k) : g.height o i < g.height o k → g.height o i + 100*T.θ ≤ g.height o k := by
    unfold height
    rw [add_lt_add_iff_left,add_assoc,add_le_add_iff_left]
    exact T.tgap i k
  have hh := kill_grid g.sp T.pos (P := mainPage) (u := cross (lane o)) _ ht'
    (fun k => by simpa [hit] using (ht k).cross (lane o)) hv hz h j
  rwa [Finset.sum_eq_single_of_mem j (by simp) (fun i hi hn => ?_)] at hh
  simp [height] at hi
  exact (hn (T.inj i j hi.1 hi.2)).elim

/-! ## Consequences for a linked pair -/

structure Aligned (Y : Layer X) (c : ℝ) (x y : X.A) : Prop where
  left : Y.Firm c x
  right : Y.Firm c y
  kill {z : X.A} : Y.Firm c z → (Y.High c (z*x) ↔ Y.High c (z*y))

theorem Link.align (h : Link x y) (hx : X.aug x = 0) (hy : X.aug y = 0) :
    Light (fun Y => ∀ c, 1 ≤ c → Y.V c x 0 → Aligned Y c x y) := by
  apply (((light_firm hx).and (light_firm hy)).and (h.go.kill.and h.back.kill)).imp
  rintro Y ⟨⟨h1,h2⟩,h3,h4⟩ c hc hv
  exact ⟨h1 c hc hv,h2 c hc (h.go.v hv), fun hz =>
    ⟨h3 c hc hv _ hz,h4 c hc (h.go.v hv) _ hz⟩⟩

theorem Aligned.kill_product (h : Aligned Y c x y) (hz : Y.Firm c z)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hk : Y.High c (z * (x^m*y^n))) : Y.High c (z*x) := by
  rw [← mul_assoc] at hk
  have h1 := high_factor hn (hz.v.mul_zero (h.left.v.pow_zero _)) hk
  rw [mul_right_comm] at h1
  have h2 := high_factor hm (hz.v.mul_zero h.right.v) h1
  rw [mul_right_comm] at h2
  have h3 := (h.kill (hz.mul h.left)).mpr h2
  rw [mul_assoc, ← sq] at h3
  exact high_factor (by decide) hz.v h3

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
