module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.BridgeAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Plane.Plane

/-! # Direction selection between a pair of columns

In the dimension-step context, if two k-dimensional columns are fully
straight and parallel in a realized geometry, they must coincide up
to translation, since otherwise we get a (k+1)-cube. For a fixed radius m,
therefore, we can pick a direction (signed coordinate axis) so that the distance
from the first origin to the point m steps out in the second column is
at least m plus the distance between origins divided by k.

We give a version by compactness on the *single* space of allowed metrics on
two copies of k-space. The columns need only be contractions that are
aligned on the tips of a sufficiently large axis frame, with a penalty
proportional to the deficit in straightness on this frame. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim


noncomputable section

namespace Arrow

open CAT

variable {k : ℕ}

namespace Parallel

variable {X : Type} [MetricSpace X] [CAT0 X]

def Straight (f : Plane k → X) := ∀ x y, dist (f x) (f y) = euclid x y

variable {f g : Plane k → X}

theorem Straight.blend (hf : Straight f) {t} (ht : t ∈ Set.Icc (0:ℝ) 1) (x y) :
    f ((1-t) • x + t • y) = mix t (f x) (f y) :=
  Plane.mix_of_dist (fun x y => (hf x y).le) (hf ..) ht

omit [CAT0 X] in
theorem Straight.shift (hf : Straight f) (z) : Straight (fun x => f (z+x)) :=
  fun x y => (hf ..).trans (Plane.add_left z x y)

/-- Bounded distance two flats apart is constant (supremum + reflection). -/
theorem parallel_eq (hf : Straight f) (hg : Straight g)
    {C} (h : ∀ x, dist (f x) (g x) ≤ C) (x y) :
    dist (f x) (g x) = dist (f y) (g y) := by
  let d z := dist (f z) (g z)
  have b : BddAbove (Set.range d) := ⟨C, by rintro _ ⟨z,rfl⟩; exact h z⟩
  have eq (x) : d x = iSup d := by
    have s : iSup d ≤ 1/2*d x + 1/2*iSup d := by
      apply ciSup_le
      intro z
      let w := z+z-x
      have e : (1-(1/2:ℝ)) • x + (1/2:ℝ) • w = z := by
        ext i; simp [w]; ring
      unfold d
      rw [← e, hf.blend in_half, hg.blend in_half]
      apply (dist_mix_mix_le in_half ..).trans
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_ciSup b w) (by norm_num))
    linarith only [s,le_ciSup b x]
  exact (eq x).trans (eq y).symm

theorem parallel_translate (hf : Straight f) (hg : Straight g)
    (h : ∀ x, dist (f x) (g x) ≤ 1) (x y) :
    dist (f x) (g y) = dist (f 0) (g (-x + y)) := by
  let z := -x + y
  have bd (w) : dist (f w) (g (z+w)) ≤ 1 + euclid 0 z := by
    apply (dist_triangle _ (g w) _).trans
    refine add_le_add (h w) (le_of_eq ?_)
    rw [hg,add_comm z w]
    simpa using Plane.add_left w 0 z
  simpa [show z+x = y by dsimp [z]; abel] using parallel_eq hf (hg.shift z) bd x 0

variable [CompleteSpace X]

theorem projection (hg : Straight g) (p : X) :
    ∃ z, ∀ x, dist p (g z)^2 + euclid z x ^ 2 ≤ dist p (g x)^2 := by
  have convex : MixClosed (Set.range g) := by
    constructor
    rintro t ht _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_, hg.blend ht x y⟩
  have e : Isometry (g ∘ Plane.emb.symm) :=
    isometry_iff_dist_eq.mpr fun x y => (hg ..).trans (Plane.symm_dist ..)
  have closed : IsClosed (Set.range g) := by
    simpa [Set.range_comp] using e.isClosedEmbedding.isClosed_range
  obtain ⟨_,⟨z,rfl⟩,h⟩ := convex.exists_project closed (Set.range_nonempty _) p
  exact ⟨z,fun x => by rw [← hg]; exact h _ ⟨x,rfl⟩⟩

theorem parallel_layers (hf : Straight f) (hg : Straight g)
    (h : ∀ x, dist (f x) (g x) ≤ 1) :
    ∃ z, ∀ x y, dist (f x) (g (z+y)) ^ 2 = dist (f 0) (g z)^2 + euclid x y ^ 2 := by
  obtain ⟨z,hz⟩ := projection hg (f 0)
  have ge x y : dist (f 0) (g z)^2 + euclid x y ^ 2 ≤ dist (f x) (g (z+y)) ^ 2 := by
    rw [parallel_translate hf hg h x (z+y)]
    have e := Plane.add_left (-x + z) x y
    rw [show -x+z+x = z from by abel,add_assoc] at e
    rw [← e]
    exact hz _
  have diag x : dist (f x) (g (z+x)) = dist (f 0) (g z) := by
    rw [parallel_translate hf hg h,show -x+(z+x) = z by abel]
  refine ⟨z,fun x y => le_antisymm ?_ (ge x y)⟩
  have q := quad_strong (f x) (f y) (g (z+y)) (g (z+x))
  rw [diag,dist_comm _ (f x),diag,hf,hg,Plane.add_left] at q
  linarith only [q, ge y x,
    sq_nonneg (dist (mid (f x) (g (z+y))) (mid (f y) (g (z+x))))]

theorem projected_eq (hs : Step k) (hx : Allowed (dist : X → X → ℝ))
    (hf : Straight f) (hg : Straight g)
    (h : ∀ x, dist (f x) (g x) ≤ 1) : ∃ z, f 0 = g z := by
  obtain ⟨z,e⟩ := parallel_layers hf hg h
  refine ⟨z, ?_⟩
  by_contra hne
  let r := dist (f 0) (g z)
  let face (b : Bool) : Plane k → X := if b then fun x => g (z+x) else f
  have d (a b : Bool) x y : dist (face a x) (face b y)^2 =
      (if a=b then 0 else r^2) + euclid x y ^ 2 := by
    cases a <;> cases b <;> simp [face,hf _,hg _,e,r]
    rw [dist_comm,e,Plane.comm y x]
  let c (x : Fin (k+1) → Bool) :=
    face (x 0) (Plane.corner (r/2) (fun i => x i.succ))
  refine hs.no_cube (hx.pull c) (pow_pos (dist_pos.mpr hne) 2) ?_
  intro x y
  rw [Fin.sum_univ_succ,d,Plane.corner_dist,show 2*(r/2) = r by ring]

theorem ray_gap [NeZero k] (x : Plane k) {m : ℝ} (hm : 0 ≤ m) :
    ∃ (i : Fin k) (b : Bool), euclid x 0 + k*m ≤ k * euclid x (ray m i b) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))
  have u : euclid x 0 ≤ k*|x i| := by
    rw [← sq_le_sq₀ Plane.nonneg (by positivity),Plane.sq,mul_pow]
    apply le_trans (Finset.sum_le_sum fun j _ => show (x j - (0 : Plane k) j)^2 ≤ |x i|^2 by
      rw [Pi.zero_apply,sub_zero,← sq_abs (x j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ _)) _)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hk]) (sq_nonneg _)
  have step (b) (hb : |x i| + m = |x i - ray m i b i|) :
      euclid x 0 + k*m ≤ k * euclid x (ray m i b) := by
    apply (add_le_add u le_rfl).trans
    rw [← mul_add,hb]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sq_le_sq₀ (abs_nonneg _) Plane.nonneg,sq_abs,Plane.sq]
    exact Finset.single_le_sum (f:=fun j => (x j - ray m i b j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rcases le_total 0 (x i) with hi|hi
  · exact ⟨i,false,step false (by simp [abs_of_nonneg hi,abs_of_nonneg (add_nonneg hi hm)])⟩
  · exact ⟨i,true,step true (by
      simp [abs_of_nonpos hi, abs_of_nonpos (sub_nonpos.mpr (hi.trans hm))]
      ring)⟩

end Parallel

open _root_.Filter Filter

abbrev Pt (k : ℕ) := Bool × Plane k
abbrev Table (k : ℕ) := Pt k → Pt k → ℝ

def center (d : Table k) := d (false,0) (true,0)

def arrow (m : ℝ) (d : Table k) (i : Fin k) (b : Bool) :=
  d (false,0) (true,ray m i b)

/-- Each column contracts, and the origins are at most one apart. -/
def Good (d : Table k) : Prop :=
  Allowed d ∧ (∀ b x y, d (b,x) (b,y) ≤ euclid x y) ∧ center d ≤ 1

def IdealOn (s : Set (Plane k)) (d : Table k) : Prop :=
  (∀ b, ∀ x ∈ s, ∀ y ∈ s, d (b,x) (b,y) = euclid x y) ∧
  (∀ x ∈ s, d (false,x) (true,x) ≤ 1)

theorem ideal_arrow (hs : Step k) {d : Table k}
    (hd : Allowed d) (hi : IdealOn Set.univ d) {m : ℝ} (hm : 0 ≤ m) :
    ∃ i b, center d + k*m ≤ k * arrow m d i b := by
  have : NeZero k := ⟨(Nat.ne_of_gt hs.pos)⟩
  obtain ⟨X,_,_,_,hx,f,e⟩ := hd.realize
  have line b x y := (e ..).trans (hi.1 b x trivial y trivial)
  obtain ⟨z,hz⟩ := Parallel.projected_eq hs hx (f:=fun x => f (false,x))
    (g:=fun x => f (true,x)) (line _) (line _)
    (fun x => (e ..).trans_le (hi.2 x trivial))
  obtain ⟨i,b,h⟩ := Parallel.ray_gap z hm
  exact ⟨i,b,by rw [center, arrow, ← e, ← e,hz,line,line]; exact h⟩

open Set

theorem compact : IsCompact {d : Table k | Good d} := by
  let u : Table k := fun x y => euclid x.2 0 + (1 + euclid 0 y.2)
  apply (isCompact_Icc (a:=0) (b:=u)).of_isClosed_subset
  · simp only [Good,_root_.Set.ofPred_and]
    refine (isClosed_allowed _).inter (IsClosed.inter ?_ (isClosed_le ?_ continuous_const))
    · simp only [_root_.Set.ofPred_forall]
      refine isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le (by fun_prop) continuous_const
    · unfold center
      fun_prop
  rintro d ⟨hd,l,c⟩
  refine ⟨fun x y => hd.nonneg ..,?_⟩
  rintro ⟨a,x⟩ ⟨b,y⟩
  refine (hd.triangle _ (a,0) _).trans (add_le_add (l ..)
    ((hd.triangle _ (b,0) _).trans (add_le_add ?_ (l ..))))
  cases a <;> cases b <;> first | exact c | rw [hd.self]; norm_num | rw [hd.comm]; exact c

theorem ideal_closed (s : Set (Plane k)) : IsClosed {d | IdealOn s d} := by
  simp only [IdealOn,_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const)

/-- Closed bad case (with reserved slack ε). -/
def Bad (m ε : ℝ) (d : Table k) : Prop :=
  ∀ i b, k * arrow m d i b + ε ≤ center d + k*m

theorem bad_compact (m ε : ℝ) : IsCompact {d : Table k | Good d ∧ Bad m ε d} := by
  simp only [Bad,arrow,center,_root_.Set.ofPred_and,_root_.Set.ofPred_forall]
  exact compact.inter_right (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) (by fun_prop))

theorem bounded (hs : Step k) {m ε : ℝ} (hm : 0 ≤ m) (he : 0 < ε) :
    ∃ M : ℕ, m < M ∧ ∀ d : Table k, Good d → Bad m ε d →
      ¬ IdealOn {x | Plane.Inside M x} d := by
  let U (r : ℝ) := {d : Table k | IdealOn {x | Plane.Inside r x} d}ᶜ
  have mo : Monotone U := by
    intro r s h d hn hi
    have up (x : Plane k) (hx : Plane.Inside r x) : Plane.Inside s x := fun i => (hx i).trans h
    exact hn ⟨fun b x hx y hy => hi.1 b x (up _ hx) y (up _ hy),
      fun x hx => hi.2 x (up _ hx)⟩
  have cv : {d : Table k | Good d ∧ Bad m ε d} ⊆ ⋃ r, U r := by
    rintro d ⟨g,b⟩
    rw [Set.mem_iUnion]
    by_contra h
    have all (r) : IdealOn {x | Plane.Inside r x} d := by_contra fun hn => h ⟨r, hn⟩
    have full : IdealOn Set.univ d := by
      constructor
      · intro i x _ y _
        obtain ⟨r,hx,hy⟩ := ((Plane.eventually_inside x).and (Plane.eventually_inside y)).exists
        exact (all r).1 i _ hx _ hy
      · intro x _
        obtain ⟨r,hx⟩ := (Plane.eventually_inside x).exists
        exact (all r).2 _ hx
    obtain ⟨i,j,hij⟩ := ideal_arrow hs g.1 full hm
    linarith only [hij,b i j,he]
  obtain ⟨r,hr⟩ := (bad_compact m ε).elim_directed_cover U
    (fun _ => (ideal_closed _).isOpen_compl) cv mo.directed_le
  obtain ⟨M,hM⟩ := exists_nat_gt (max m r)
  obtain ⟨mm,rm⟩ := max_lt_iff.mp hM
  exact ⟨M,mm,fun _ g b => mo rm.le (hr ⟨g,b⟩)⟩

def deficit (M : ℝ) (d : Table k) :=
  ∑ p : Bool × Fin k, (2*M - d (p.1, ray M p.2 false) (p.1, ray M p.2 true))

def Close (M : ℝ) (d : Table k) :=
  ∀ i b, d (false,ray M i b) (true, ray M i b) ≤ 1

variable {M : ℝ} {d : Table k}

theorem entry (hM : 0 < M) (g : Good d) (b i) :
    0 ≤ 2*M - d (b, ray M i false) (b, ray M i true) :=
  sub_nonneg.mpr ((g.2.1 ..).trans_eq (by rw [Plane.ray_dist,abs_of_pos hM]))

theorem nonneg (hM : 0 < M) (g : Good d) : 0 ≤ deficit M d :=
  Finset.sum_nonneg fun _ _ => entry hM g _ _

/-- Hull consequent to full saturation on a single axis frame. -/
theorem ideal (hk : 0 < k) (hM : 0 < M) (g : Good d) (hc : Close M d)
    (hz : deficit M d = 0) : IdealOn {x | Plane.Inside M x} d := by
  obtain ⟨X,_,_,_,_,p,e⟩ := g.1.realize
  let f b x := p (b,x)
  have lip b x y : dist (f b x) (f b y) ≤ euclid x y :=
    (e ..).trans_le (g.2.1 ..)
  have rays b i t : ray M i t ∈ Plane.sat (f b) := by
    change dist (f _ _) _ = _
    rw [← Plane.ray_opposite]
    have eq : d (b, ray M i false) (b, ray M i true) = 2*M := by
      unfold deficit at hz
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => entry hM g ..)] at hz
      exact (sub_eq_zero.mp (hz (b,i) (Finset.mem_univ _))).symm
    have sf : dist (f b (ray M i false)) (f b (ray M i true)) =
        euclid (ray M i false) (ray M i true) := by
      rw [Plane.ray_dist,abs_of_pos hM]
      exact (e ..).trans eq
    cases t
    · exact sf
    · rw [dist_comm,Plane.comm]; exact sf
  have inner b {x} (hx : Plane.Inside M x) : x ∈ Plane.sat (f b) :=
    Plane.convex_inside hk (Plane.convex_sat (lip b)) hM (rays b) hx
  constructor
  · exact fun b x hx y hy =>
      (e ..).symm.trans (Plane.dist_of_sat (lip b) (inner b hx) (inner b hy))
  · intro x hx
    rw [← e]
    exact (Plane.convex_inside hk (Plane.convex_near (lip false) (lip true) 1) hM
      (fun i b => ⟨rays .., rays .., (e ..).trans_le (hc i b)⟩) hx).2.2

theorem choose (hs : Step k) {m ε : ℝ} (hm : 0 ≤ m) (he : 0 < ε) :
    ∃ M : ℕ, m < M ∧ ∀ᶠ r : ℝ in atTop, ∀ d : Table k, Good d → Close M d →
      ∃ i b, center d + k*m ≤ k * arrow m d i b + ε + r * deficit M d := by
  obtain ⟨M,hM,hn⟩ := bounded hs hm he
  have mp := hm.trans_lt hM
  let s := {d : Table k | Good d ∧ Bad m ε d} ∩ {d | Close M d}
  obtain ⟨c,hc,bound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ d ∈ s, c ≤ deficit M d := by
    by_cases sne : s.Nonempty
    swap
    · exact ⟨1,zero_lt_one,fun d hd => (sne ⟨d,hd⟩).elim⟩
    have comp : IsCompact s := by
      refine (bad_compact ..).inter_right ?_
      simp only [Close,_root_.Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun b => isClosed_le
        (by fun_prop) continuous_const
    have cont : Continuous (deficit (k:=k) M) := by unfold deficit; fun_prop
    obtain ⟨d,⟨⟨g,b⟩,cl⟩,h⟩ := comp.exists_isMinOn sne cont.continuousOn
    have pos : 0 < deficit M d := (nonneg mp g).lt_of_ne (fun z =>
      hn d g b (ideal hs.pos mp g cl z.symm))
    exact ⟨_,pos,fun _ hx => h hx⟩
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop ((1+k*m)/c)] with r hr rb
  intro d g cl
  by_cases b : Bad m ε d
  · let i : Fin k := ⟨0,hs.pos⟩
    have a : 0 ≤ arrow m d i false := g.1.nonneg ..
    refine ⟨i,false,?_⟩
    calc
      _ ≤ 1 + k*m := add_le_add g.2.2 le_rfl
      _ ≤ r*c := (div_le_iff₀ hc).mp rb
      _ ≤ r*deficit M d := mul_le_mul_of_nonneg_left (bound d ⟨⟨g,b⟩,cl⟩) hr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · unfold Bad at b
    push Not at b
    obtain ⟨i,b,h⟩ := b
    exact ⟨i,b,h.le.trans (le_add_of_nonneg_right (mul_nonneg hr (nonneg mp g)))⟩

end Arrow
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
