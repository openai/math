module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Crew
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Rack.Parallel

/-!
# Parallel wash estimate

A kit of binning data gets a work crew certified as ready.
The harvest is a subquadratic estimate on its wash.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long
open CategoryTheory P3.Stars P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth Rack

lemma FineGuard.relax {t : ℝ} {U U' B W m : Window} {a b : ℝ} (le : U ≤ U')
    (h : FineGuard t B W a b m U) :
    FineGuard t B W a b m U' := {h with le := h.le.trans le}

namespace Scene
variable {I J : Type}

/-! ### Resolution -/

open Real
variable (s : Scene)

def depth : ℕ := ⌊log s.g.T / log 2⌋₊

def resolution (m : ℕ) : ℕ := 2 ^ min m s.depth

lemma resolution_pos (m) : 0 < s.resolution m := pow_pos (by decide) _

lemma resolution_cast (m) : (s.resolution m : ℝ) = 2 ^ min m s.depth := by simp [resolution]

lemma resolution_le (m) : (s.resolution m : ℝ) ≤ 2 ^ m := by
  rw [resolution_cast]
  exact pow_le_pow_right₀ (by norm_num) (min_le_left ..)

lemma resolution_fine (m) : (s.resolution m : ℝ) ≤ s.g.T := by
  rw [resolution_cast, ← Real.log_le_log_iff (by positivity) s.g.pos,log_pow,
    ← le_div_iff₀ (log_pos (by norm_num))]
  apply le_trans (Nat.cast_le.mpr (min_le_right ..))
  have := Real.log_nonneg (show 1 ≤ s.g.T by linarith [s.g.large])
  exact Nat.floor_le (by positivity)


lemma depth_ok : logpace s.g.T ≤ 4 * (s.depth + 1 : ℝ) := by
  have l : log s.g.T < (s.depth+1:ℝ) * log 2 :=
    (div_lt_iff₀ (log_pos (by norm_num))).mp (Nat.lt_floor_add_one _)
  have h : pace s.g.T ≤ 2*s.g.T := by
    rw [pace,abs_of_pos s.g.pos]
    linarith [s.g.large]
  have u := log_le_log (pace_pos _) h
  rw [Real.log_mul (by norm_num) s.g.pos.ne'] at u
  rw [logpace]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma errorBound {m : ℕ} {e d : ℝ}
    (width : d ≤ 3 * s.g.T / s.resolution m)
    (err : s.g.T * (e - b₀) ≤ cap * (3 + d)) :
    e ≤ b₀ + 6 * cap / 2 ^ min m s.depth := by
  rw [← sub_le_iff_le_add',← resolution_cast]
  have pos : 0 < (s.resolution m : ℝ) := Nat.cast_pos.mpr (s.resolution_pos _)
  refine le_of_mul_le_mul_left (err.trans ?_) s.g.pos
  rw [← mul_div_assoc, le_div_iff₀ pos, mul_assoc]
  rw [le_div_iff₀ pos] at width
  exact (mul_le_mul_of_nonneg_left (show _ ≤ 6*s.g.T by
    linarith [s.resolution_fine m]) (mul_nonneg (by norm_num) b₀_pos.le)).trans_eq (by unfold cap; ring)

/-! ### Near-criticality -/

inductive Recipe
  | probeTail | probeHead | endTail

namespace Recipe

variable (s : Scene) (p : Recipe)

def field : Strip := match p with
  | .probeTail =>
      ⟨2*s.g.T-1,4.04*s.g.T+1,by linarith [s.g.large],true⟩
  | .probeHead => s.range
  | .endTail =>
      ⟨0.01*s.g.T,0.03*s.g.T,by linarith [s.g.large],true⟩

lemma width : (p.field s).width ≤ 3*s.g.T := by
  cases p <;> dsimp [Strip.width,field,range] <;> linarith [s.g.large]

lemma bounds : 0 ≤ (p.field s).lo ∧ (p.field s).hi ≤ 5*s.g.T := by
  cases p <;> dsimp [field,range] <;> constructor <;> linarith [s.g.large]

def window (u : Strip) : Window := match p with
  | .probeHead => s.g.shape.headBin u.lo u.hi
  | .probeTail | .endTail => s.g.shape.tailBin u.lo u.hi

def pack (u : Strip) : Ticket.Bin := ⟨u.set,p.window s u,(gate s.g.toHorizon u.lo u.hi)⟩

def bins (k : ℕ) : Ticket.Bins := ⟨s.resolution k, fun i => p.pack s ((p.field s).part i)⟩

variable {r : Rack} {t : Ticket Job} {d : Test r}

lemma bubbles {m : Window} (lower : b₀ * (1 + s.g.T⁻¹ ^ 2) ≤ m.mass) :
    Bubbles b₀ s.g.T m := by
  have le : s.g.T ≤ pace s.g.T := by rw [pace,abs_of_pos s.g.pos]; linarith
  have := s.g.pos
  have := b₀_pos
  apply le_trans _ lower; gcongr

lemma children {k : ℕ} (lo : k < s.depth) :
    (p.bins s k).Children (p.bins s (k+1)) := by
  intro i
  have e : s.resolution (k+1) = s.resolution k * 2 := by
    simp [resolution,min_eq_left (show k+1 ≤ s.depth from lo),min_eq_left lo.le,pow_succ]
  obtain ⟨j,h,a,b⟩ := (p.field s).parent e i
  refine ⟨j,h,?_⟩
  cases p with
  | probeHead => exact s.g.shape.head_mono a b
  | probeTail | endTail => exact s.g.shape.tail_mono a b

structure Proper (p : Recipe) (s : Scene) (t : Ticket Job) (d : Test r) : Prop where
  ne : t.i ≠ r.center
  old : (p.field s).set ⊆ t.gate.interval
  field {x} : x ∈ d.times → x ∈ t.region r → Rack.time r t.i x ∈ (p.field s).set
  cook (u : Strip) : (p.field s).lo ≤ u.lo → u.hi ≤ (p.field s).hi →
    FineGuard s.g.T (s.g.W t.m) (d.wind t.i) u.lo u.hi (p.window s u) (d.wind t.j)

variable {s p}

lemma Proper.good (h : p.Proper s t d) (ok : t.Ok s.g.W d)
    (k : ℕ) :
    (p.bins s k).Good b₀ s.g.T t s.g.W d where
  disjoint := (p.field s).disjoint
  cover _ hx hx' := (p.field s).cover (s.resolution_pos _) (h.field hx hx')
  good i := by
    let w := p.field s
    let u := w.part i
    have sp := h.cook u (w.low i) (w.high i)
    refine ⟨u.ord,(w.sub i).trans h.old,(fun _ h => u.bound h),bubbles s sp.lower,sp.le,?_⟩
    refine ⟨(d.small_shrink ..).leaf ok.leaf,ok.attach,ok.ne,fun eq => (h.ne eq).elim,fun _ => ?_⟩
    erw [Test.small_wind, d.small_ne ok.ne]
    exact sp.gated _

lemma Proper.excess (h : p.Proper s t d) (k : ℕ) (lo : k ≤ s.depth) (i) :
    ((p.bins s k).bin i).w.mass ≤ b₀ + 6 * cap / 2 ^ k := by
  let w := p.field s
  let u := w.part i
  have sp := h.cook u (w.low i) (w.high i)
  have z : u.width ≤ 3*s.g.T / s.resolution k := by
    change (w.part (n := s.resolution k) i).width ≤ _
    rw [w.width_part]
    exact div_le_div_of_nonneg_right (p.width s) (by positivity)
  have b := s.errorBound z (sp.error.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (by linarith [s.g.inv_T_le]) u.width) (mul_nonneg (by norm_num) b₀_pos.le)))
  rwa [min_eq_left lo] at b

lemma control (p : Recipe) (s : I → Scene) (k : I → ℕ) :
    Window.Control
      (fun x : Σ i, Fin (p.bins (s i) (k i)).n => timebase s x.1)
      (fun x => ((p.bins (s x.1) (k x.1)).bin x.2).w) := by
  let D := Σ i, Fin ((s i).resolution (k i))
  let T (x : D) := (s x.1).g.T
  let u (x : D) := (p.field (s x.1)).part x.2
  have a x : 0 ≤ (u x).lo := (p.bounds (s _)).1.trans ((p.field (s _)).low x.2)
  have b x : (u x).hi ≤ 5*T x :=
    ((p.field (s _)).high x.2).trans (p.bounds (s _)).2
  have t := (Lin.refl T).const_mul 5
  have lo : Lin T (fun x => (u x).lo) :=
    t.of_le' (fun x => by rw [abs_of_nonneg (a x)]; exact (u x).le.trans (b x))
  have hi : Lin T (fun x => (u x).hi) :=
    t.of_le' (fun x => by rw [abs_of_nonneg ((a x).trans (u x).le)]; exact b x)
  have g x : curve.threshold ≤ T x := (s x.1).g.ge
  cases p with
  | probeHead => exact curve.ctl_headBin T g lo hi
  | probeTail | endTail => exact curve.ctl_tailBin T g lo hi

end Recipe

structure Straight (s : Scene) {r : Rack} (t : Ticket Job) (d : Test r) : Prop where
  center : t.i = r.center
  gate : t.gate = .all
  full : s.g.W t.m = d.wind t.j
  lower : Bubbles b₀ s.g.T (s.g.W t.m)

def Matches (p : Option Recipe) (s : Scene) {r : Rack} (t : Ticket Job) (d : Test r) :=
  match p with
  | some p => p.Proper s t d
  | none => Straight s t d

variable {s : I → Scene}
  {C : Type*} [Category* C] [Preadditive C] [RankCat C] [Price C]

/-! ### Classy expansion over subsets -/

section

variable {K : I → Type}

abbrev Subsets (L : ∀ i, Finset (K i)) := Σ i, ↥(L i).powerset

lemma Subsets.le {L : ∀ i, Finset (K i)} (p : Subsets L) :
    p.2.val ⊆ L p.1 := Finset.mem_powerset.mp p.2.property

lemma Modest.card (m : Modest s) (L : ∀ i, Finset (s i).Node) :
    Lin (timebase s) (fun i => (L i).card) :=
  m.nat.of_le' (fun i => by
    rw [Nat.abs_cast,← (s i).card_node]
    exact_mod_cast Finset.card_le_univ (L i))

lemma cost_subsets (L : ∀ i, Finset (K i))
    (size : Lin (timebase s) (fun i => (L i).card)) :
    ExpLin (timebase s) (fun i => Fintype.card ↥(L i).powerset) := by
  simp only [Fintype.card_coe,Finset.card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact expLin_pow size 2

variable {r : I → Rack} {W : I → Job → Window}
  {X : ∀ i, Pond (r i).domain (W i) C}
  {q : Rapid (timebase s) b₀ X}
  {d : ∀ i, Test (r i)}
  {f g : ∀ i, (K i) → End ((X i).obj (d i))}
  {base : I → ℝ}
  {L : ∀ i, Finset (K i)}

lemma classy_neg_prod (h : Classy q base (fun i => nprod (L i) (f i))) :
    Classy q base (fun i => nprod (L i) (fun j => -f i j)) := by
  classical
  exact (h.ite h.neg (fun i => nprod (L i) (fun j => -f i j) = nprod (L i) (f i))).congr
    (fun i => by
      split
      · exact Eq.symm ‹_›
      · exact ((nprod_neg_or ..).resolve_left ‹_›).symm)

lemma classy_expand [∀ i, DecidableEq (K i)] (m : Lin (timebase s) (fun i => (L i).card)) (x : ∀ i, End ((X i).obj (d i)))
    (cf : ∀ i, Cross (L i) (f i) (f i))
    (cg : ∀ i, Cross (L i) (g i) (g i))
    (cross : ∀ i, Cross (L i) (f i) (g i))
    (hf : Classy (q.comp Sigma.fst) (base ∘ Sigma.fst)
      (fun p : Subsets L => nprod (L p.1 \ p.2.val) (f p.1)))
    (hg : Classy (q.comp Sigma.fst) (base ∘ Sigma.fst)
      (fun p : Subsets L => nprod p.2.val (g p.1) * x p.1)) :
    Classy q base (fun i => nprod (L i) (fun j => f i j + g i j) * x i) := by
  refine (Classy.sum (q:=q) (base:=base)
    (F:=fun i J => nprod (L i \ J.val) (f i) * (nprod J.val (g i) * x i))
    (cost_subsets L m) (hf.mul hg)).congr fun i => ?_
  rw [expand (cf i) (cg i) (cross i),Finset.sum_mul,← Finset.sum_attach (L i).powerset]
  simp only [mul_assoc]
  rfl

lemma classy_one_sub (m : Lin (timebase s) (fun i => (L i).card))
    (cf : ∀ i, Cross (L i) (f i) (f i))
    (hf : Classy (q.comp Sigma.fst) (base ∘ Sigma.fst)
      (fun p : Subsets L => nprod p.2.val (f p.1))) :
    Classy q base (fun i => nprod (L i) (fun j => 1 - f i j)) := by
  classical
  have hn := classy_neg_prod (s:=s ∘ Sigma.fst) hf
  simpa only [mul_one,sub_eq_add_neg] using classy_expand (q:=q) (base:=base) (L:=L)
    (f:=fun _ _ => 1) (g:=fun i j => -f i j) m (fun _ => 1)
    (fun _ _ _ _ _ _ => .one_left _)
    (fun i _ a _ b ne => (cf i a b ne).neg_left.neg_right)
    (fun _ _ _ _ _ _ => .one_left _)
    ((Classy.id (fun p : Subsets L => d p.1)).congr fun _ => by rw [nprod_const,one_pow]; rfl)
    (hn.congr fun _ => by rw [mul_one])

end

/-! ### Parallel work -/

open Depth.RankCat

omit [Price C] in
abbrev Base {a : ∀ i, (s i).Canopy} (X : ∀ i, (a i).fixed C) :=
  fun i => rk (𝟙 ((X i).obj (a i).bare))

variable [RankAdd C]

variable {a : ∀ i, (s i).Canopy}

structure Ready (w : ∀ i, (a i).Work) where
  modest : Modest s
  gate : Gate.Control (timebase s) (fun i => (a i).gate)
  rp : Option Recipe
  rq : Recipe
  front (i : I) (j : (s i).Node) : j ∈ (w i).pool →
    Matches rp (s i) ((w i).top j) (a i).wide
  back (i : I) (j : (s i).Node) : j ∈ (w i).pool →
    rq.Proper (s i) ((s i).wing j) (a i).wide

namespace Ready

variable {w : ∀ i, (a i).Work} (r : Ready w)

def reindex (v : J → I) : Ready (fun j => w (v j)) :=
  ⟨r.modest.reindex v,r.gate.comp v,r.rp,r.rq,fun j => r.front (v j),fun j => r.back (v j)⟩

variable {X : ∀ i, (a i).fixed C}
  (q : Rapid (timebase s) b₀ X)
  (L : ∀ i, Finset (s i).Node)
  (sub : ∀ i, L i ⊆ (w i).pool)

include q

lemma parallel (m : Modest s) (p : Option Recipe)
    (t : ∀ i, (s i).Node → Ticket Job)
    (ok : ∀ i j, j ∈ L i → (t i j).Ok (s i).g.W (a i).wide)
    (apart : ∀ i, Pairwise (fun j k => (t i j).Apart (t i k)))
    (ctl : Gate.Control (fun x : Σ i, ↥(L i) => timebase s x.1)
      (fun x => (t x.1 x.2).gate))
    (h : ∀ i j, j ∈ L i → Matches p (s i) (t i j) (a i).wide) :
    Classy q (Base X) (fun i => nprod (L i) (fun j => click (X i) (a i).wide (t i j))) := by
  let y i (j : L i) := Ticket.reset (X i) (ok i j j.property)
  suffices b : Classy q (Base X) (fun i => nprod (M := End _) Finset.univ (y i)) from
    b.congr fun i => by
      rw [nprod_attach_univ (L i) _ (fun _ _ ne => click_comm (q.here.laws i) (apart i ne))]
      exact nprod_congr (M := End _) fun j _ => (click_eq _ (ok i _ j.property)).symm
  have fit := m.wide a
  cases p with
  | some p =>
    have sp i (j : L i) : p.Proper (s i) (t i j) (a i).wide := h i _ j.property
    let z i : Nest (s i).g.W b₀ (timebase s i) (a i).wide ↥(L i) :=
      { t j := t i j
        ok j := ok i _ j.property
        apart := fun _ _ ne => apart i (Subtype.val_injective.ne ne)
        pos := b₀_pos
        depth := (s i).depth
        bins _ := p.bins (s i)
        good j := (sp i j).good (ok i _ j.property)
        nested _ _ := p.children _ }
    have guided : Guided (timebase s) z :=
      { fit
        clip := (fit.comp Sigma.fst).clipped ctl
        ctrl := p.control (fun w : (Σ i, ↥(L i)) × ℕ => s w.1.1) Prod.snd
        count := ⟨1,fun i _ k => by rw [one_mul]; exact (s i).resolution_le k⟩
        excess := ⟨6*cap,fun i j => (sp i j).excess⟩
        depth := ⟨4,fun i => (s i).depth_ok⟩ }
    exact (q.classy_parallel z guided).widen
      ((q.engulf_base z (fun i _ => (s i).resolution_pos _)).trans
        (q.engulf_sprout fit (fun i => (a i).wide_broad.toSprout)))
  | none =>
    have sp i (j : L i) : Straight (s i) (t i j) (a i).wide := h i _ j.property
    let v i (j : L i) := ((q.aq i).raise (t i j)).m
    have z i : Jets (timebase s i) (a i).wide (fun j : L i => (t i j).j) (v i) :=
      { leaf j := (ok i _ j.property).leaf
        inj := fun _ _ e => Subtype.ext (by_contra fun ne => (apart i ne).ne e)
        eq j := (sp i j).full
        bubbles j := (sp i j).lower }
    refine (q.classy_flush (Base X) fit z).congr fun i => ?_
    refine nprod_congr (M := End _) fun j _ => ?_
    refine Eq.trans ?_ ((q.aq i).replay (ok i _ j.property))
    change button (q.aq i) ((z i).ok j) = _
    congr 1
    unfold v Spring.atRoot Aquifer.raise
    rw [(sp i j).gate, (sp i j).center]

include r

include sub in
lemma moves :
    Classy q (Base X) (fun i => nprod (L i) ((w i).move (X i))) := by
  have f := parallel q L r.modest r.rp (fun i => (w i).top)
    (fun i _ h => (w i).hinge (sub i h))
    (fun _ _ _ ne => apart_hinge ne)
    (r.gate.comp Sigma.fst)
    (fun i _ h => r.front i _ (sub i h))
  have b := parallel q L r.modest r.rq (fun i => (s i).wing)
    (fun i _ h => (w i).wing (sub i h))
    (fun _ _ _ ne => apart_wing ne)
    Gate.Control.all
    (fun i _ h => r.back i _ (sub i h))
  have b' : Classy q (Base X) (fun i => nprod (L i) ((w i).back (X i))) :=
    b.congr fun i => nprod_congr (M := End _) fun j h => ((w i).back_eq _ (sub i h)).symm
  exact (f.mul b').congr fun i =>
    have l := q.here.laws i
    (nprod_mul ((w i).front_comm l) ((w i).back_comm l) ((w i).cross l) _).symm

omit r q in
lemma zero_out {R J : Type*} [MonoidWithZero R] (f : J → R) {s : Finset J}
    (h : ∃ j ∈ s, f j = 0) : nprod s f = 0 :=
  List.prod_eq_zero (by simpa)

lemma move_all :
    Classy q (Base X) (fun i => nprod (L i) ((w i).move (X i))) := by
  let H i := L i ⊆ (w i).pool
  let v : Subtype H → I := Subtype.val
  refine Classy.cases H ((r.reindex v).moves (q.comp v) _ (fun i => i.2))
    (Classy.zero.congr fun i => Eq.symm ?_)
  obtain ⟨j,hj,out⟩ := Finset.not_subset.mp i.2
  exact zero_out ((w i.val).move (X i.val)) ⟨j,hj,(w i.val).move_off _ out⟩

lemma rain :
    Classy q (Base X) (fun i => (w i).rain (X i) (L i)) :=
  classy_one_sub (r.modest.card L)
    (fun i => ((w i).move_comm (q.here.laws i)).pw (L i))
    ((r.reindex _).move_all (q.comp Sigma.fst) (fun j : Subsets L => j.2.val))

end Ready

omit [RankAdd C] in
lemma harvest {X : ∀ i, (a i).fixed C} (m : Modest s)
    {q : Rapid (timebase s) b₀ X}
    {x : ∀ i, End ((X i).obj (a i).bare)} {y : ∀ i, End ((X i).obj (a i).wide)}
    (good : Classy q (Base X) y)
    (lift : ∀ i, Links ((a i).grow (X i)) (x i) (y i)) :
    Classy q (Base X) x := by
  have ha := m.fit (fun i => (a i).stock)
  have hb := m.wide a
  have g := q.classy_arr (Base X) ha hb (fun i => (a i).wide_broad.toSprout.restrict)
  have u := q.classy_back (Base X) hb (fun i => (a i).wide_broad)
  exact ((g.comp good).comp u).congr fun i => by
    erw [← lift i, Category.assoc]
    erw [(q.here.cube i).arr_back,Category.comp_id]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
