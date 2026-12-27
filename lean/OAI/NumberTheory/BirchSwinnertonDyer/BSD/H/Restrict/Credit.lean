module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Show

/-!
# Sweeping the rate bound along canonical paths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

open P2 SharedCat Primary

/-!
Use an outer trial to sample bin, block tuple, seed and pixel,
besides the stage. Canonical path is defined everywhere using
the canonical rosters and standard keys. We weight by score at
central pixels and look at value along the path.

For each axis, condition on earlier ages and average on columns,
future etc.; choose schedule by the desk optimization on the
ensemble of entering stations. Optimize causally, so the ensemble
is unchanged under movement of current or later scale. The loss
term (full/small menu gap) is small on average in this axis scale.
-/

variable [LinearOrder ι] [Fintype ι]

namespace Mesh

abbrev Blocks (r : Round ι) := WithBot ι → r.Bin

abbrev Trial (M : Mesh r) := r.Bin × Blocks r × Seed r × M.Pixel

abbrev Roll (r : Round ι) (i : WithBot ι) := r.Bin × r.Bin × Shuffle r i

namespace Trial
variable {M : Mesh r} (u : M.Trial) (i : WithBot ι)

def bin : r.Bin := u.1
def blocks : Blocks r := u.2.1
def seed : Seed r := u.2.2.1
def pixel : M.Pixel := u.2.2.2
def site := M.site u.pixel

def see (q) := if i = ⊥ then q else u.bin

def plug (l : Roll r i) (z : M.Site i) : M.Trial :=
  (u.see i l.1, Function.update u.blocks i l.2.1,
    Function.update u.seed i l.2.2, M.plug u.pixel i z)

lemma pixel_plug (l z) : (u.plug i l z).pixel = M.plug u.pixel i z := rfl

lemma site_plug (l z) :
    (u.plug i l z).site = Function.update u.site i z :=
  M.plug_site_fn ..

lemma bin_plug (l z) : (u.plug i l z).bin = u.see i l.1 := rfl

lemma blocks_plug (l z) : (u.plug i l z).blocks = Function.update u.blocks i l.2.1 := rfl

lemma seed_plug (l z) : (u.plug i l z).seed = Function.update u.seed i l.2.2 := rfl

lemma ext {u v : M.Trial} (b : u.bin = v.bin) (k : u.blocks = v.blocks)
    (e : u.seed = v.seed) (s : u.site = v.site) : u = v :=
  Prod.ext b (Prod.ext k (Prod.ext e (M.pixel_ext (congrFun s))))

lemma resample (g : M.Trial → ℝ) :
    𝔼 u, g u = 𝔼 u : M.Trial, 𝔼 l, 𝔼 z, g (u.plug i l z) := by
  let P := M.Trial × Roll r i × M.Site i
  let w : P → P := fun (v,l,z) ↦ (v.plug i l z,
    ((if i = ⊥ then v.bin else l.1),v.blocks i,v.seed i),v.site i)
  have inv : Function.Involutive w := by
    rintro ⟨v,⟨j,q,e⟩,z⟩
    dsimp only [w]
    apply Prod.ext
    · apply Trial.ext
      · simp [bin_plug,see]; split_ifs <;> rfl
      · simp [blocks_plug]
      · simp [seed_plug]
      · simp [site_plug]
    · simp [bin_plug,see,blocks_plug,seed_plug,site_plug]; split_ifs <;> rfl
  have h : (𝔼 x : P, g (x.1.plug i x.2.1 x.2.2)) = 𝔼 x : P, g x.1 :=
    Fintype.expect_equiv inv.toPerm _ _ (fun _ ↦ rfl)
  simpa only [P,e_prod (α:=M.Trial),e_prod (α:=Roll r i),Fintype.expect_const] using h.symm

/-! ## Weight -/

def weight := ind (M.Central u.bin u.pixel) * M.ξ u.pixel.1

lemma weight_nonneg : 0 ≤ u.weight :=
  mul_nonneg (ind_nonneg _) (M.ξ_nonneg _)

def Rest : Prop := ∀ a, a ≠ i → u.site a ∈ M.central a u.bin

def intercept := 1 - ∑ a ∈ univ.erase i, M.upper (u.site a).2

lemma weight_cap :
    u.weight = ind (u.Rest i) * ind (u.site i ∈ M.central i u.bin) *
      cap (u.intercept i) (M.upper (u.site i).2) := by
  have c : M.Central u.bin u.pixel ↔ u.Rest i ∧ u.site i ∈ M.central i u.bin := by
    refine ⟨fun h ↦ ⟨fun a _ ↦ h a,h i⟩,fun h a ↦ ?_⟩
    obtain rfl | ne := eq_or_ne a i
    · exact h.2
    exact h.1 a ne
  rw [weight,c,ind_and,cap,intercept,sub_sub,sum_erase_add _ _ (mem_univ i)]
  rfl

lemma rest_plug (l z) : (u.plug i l z).Rest i ↔ u.Rest i := by
  unfold Rest
  refine forall_congr' fun a ↦ forall_congr' fun ne ↦ ?_
  rw [site_plug,Function.update_of_ne ne]
  cases a with
  | bot => rw [bin_plug,see,_root_.ite_eq_right (Ne.symm ne)]
  | coe _ => rfl

lemma intercept_plug (l z) :
    (u.plug i l z).intercept i = u.intercept i := by
  unfold intercept; congr 1
  exact sum_congr rfl (fun _ m ↦ by rw [site_plug,Function.update_of_ne (mem_erase.mp m).1])

def atAge (y : M.Ages) : M.Trial :=
  (u.bin,u.blocks,u.seed,y,u.pixel.2)

lemma sampleAge (g : M.Trial → ℝ) :
    𝔼 u, g u = 𝔼 y, 𝔼 u : M.Trial, g (u.atAge y) := by
  rw [expect_comm,e_resample g (fun u ↦ u.pixel.1) atAge (fun _ _ ↦ ⟨rfl,rfl⟩)]

lemma rest_iff :
    u.Rest i ↔ M.Active u.bin u.pixel i ∧ M.Old (Set.Ioi i) u.pixel.1 := by
  refine ⟨fun h ↦ ⟨fun a lt ↦ h a lt.ne,fun a lt ↦
    mem_compl.mp (mem_product.mp (h a (Set.mem_Ioi.mp lt).ne')).2⟩,fun h a ne ↦ ?_⟩
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact h.1 a lt
  refine mem_product.mpr ⟨?_,mem_compl.mpr (h.2 _ gt)⟩
  cases a
  · exact (not_lt_bot gt).elim
  · exact mem_univ _

variable (s : Stage r) (P : M.Scheme s)

def trail : M.Trail :=
  ⟨u.pixel,fun a ↦ some ((M.ref s (P.byTime a u.pixel.1) (u.seed a)).key
    (Iic (u.blocks a)) u.bin (u.site a))⟩

lemma ok : (u.trail s P).OK s := fun _ ↦ Roster.key_ok ..

end Trial

/-! ## Entering desk -/

variable {I : Ink ι} {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
  (M : Mesh r) (V : Venue r I X)

namespace Trial
variable {M} (u : M.Trial) (s : Stage r) (P : M.Scheme s)

def node := (u.trail s P).node V s

lemma pick_plug (i l z) {a} (ha : a ≤ i) :
    P.pick a (u.plug i l z).pixel.1 = P.pick a u.pixel.1 :=
  P.predict a (fun _ lt ↦ Function.update_of_ne (lt.trans_le ha).ne ..)

lemma node_plug (i l z) :
    (u.plug i l z).node V s P (past i) = u.node V s P (past i) := by
  refine Trail.node_congr _ _ _ (fun a m ↦ ?_) (fun _ _ ↦ rfl)
  have lt := mem_past.mp m
  have eq : (u.plug i l z).site a = u.site a := by rw [site_plug,Function.update_of_ne lt.ne]
  refine ⟨eq,?_⟩
  dsimp only [trail]
  rw [eq,seed_plug,blocks_plug,Function.update_of_ne lt.ne,Function.update_of_ne lt.ne,
    bin_plug,see,_root_.ite_eq_right (bot_le.trans_lt lt).ne']
  exact congrArg some (M.key_congr _ _ _ rfl (u.pick_plug _ _ _ _ _ lt.le) ..)

end Trial

variable [CompleteSpace X] {f : Score X} (hf : UnitCost f)
include hf

/-- Desk given ages (depends only on earlier ones). -/
def desk (s : Stage r) (P : M.Scheme s) (i : WithBot ι) (y : M.Ages) :
    Desk M V i f M.Trial where
  station u :=
    let h := (u.atAge y).ok s P
    ⟨(u.atAge y).node V s P (past i),h.start V i,h.node_len_pos V (initial_past i),hf⟩
  active u := M.Active u.bin (u.atAge y).pixel i

lemma desk_congr {s t : Stage r} {P : M.Scheme s} {Q : M.Scheme t} {i y z}
    (face : ∀ a < i, s.face a = t.face a)
    (pick : ∀ a < i, P.pick a = Q.pick a) (age : ∀ a < i, y a = z a) :
    M.desk V hf s P i y = M.desk V hf t Q i z := by
  have site (u : M.Trial) (a) (lt : a < i) :
      (u.atAge y).site a = (u.atAge z).site a := Prod.ext rfl (age a lt)
  apply Desk.ext
  · funext u; apply Station.ext
    refine Trail.node_congr _ _ _ (fun a m ↦ ?_) (fun a m ↦ face a (mem_past.mp m))
    have lt := mem_past.mp m
    refine ⟨site u a lt,?_⟩
    dsimp only [Trial.trail]
    rw [site u a lt]
    exact congrArg some (M.key_congr _ _ _ (face a lt)
      ((P.predict _ (fun b h ↦ age b (h.trans lt))).trans (congrFun (pick a lt) z)) ..)
  · funext u; dsimp only [desk, Active]
    exact propext (forall_congr' fun a ↦ forall_congr' fun h ↦ by
      rw [← Trial.site,site u a h,Trial.site])

/-! ## Triangular recursion -/

def stepPlan (s) (P : M.Scheme s) : M.Scheme s where
  pick i y := (M.desk V hf s P i y).choice s
  small i y := (M.desk V hf s P i y).strict s
  predict _ _ _ age := by rw [M.desk_congr V hf (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) age]

lemma step_congr {s t} {P : M.Scheme s} {Q : M.Scheme t} {i}
    (face : ∀ a ≤ i, s.face a = t.face a)
    (pick : ∀ a < i, P.pick a = Q.pick a) :
    (M.stepPlan V hf s P).pick i = (M.stepPlan V hf t Q).pick i := by
  funext y; dsimp only [stepPlan,Desk.choice]
  rw [M.desk_congr V hf (fun a lt ↦ face a lt.le) pick (fun _ _ ↦ rfl),face i le_rfl]

def iterate (s) : ℕ → M.Scheme s
 | 0 => { pick := fun _ _ _ ↦ (0,0,0)
          small := fun _ _ _ ↦ Nat.zero_lt_succ _
          predict := fun _ _ _ _ ↦ rfl }
 | n+1 => M.stepPlan V hf s (iterate s n)

lemma iter_stable (s) {i n} (big : (past i).card < n) :
    (M.iterate V hf s n).pick i = (M.iterate V hf s (n+1)).pick i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [iterate,iterate]
    apply M.step_congr V hf (fun _ _ ↦ rfl)
    intro a lt
    have : (past a).card < (past i).card :=
      card_lt_card ⟨fun _ m ↦ mem_past.mpr ((mem_past.mp m).trans lt),
        fun sub ↦ lt_irrefl a (mem_past.mp (sub (mem_past.mpr lt)))⟩
    exact ih (by omega)

lemma iter_congr {s t : Stage r} (n) {i}
    (face : ∀ a ≤ i, s.face a = t.face a) :
    (M.iterate V hf s n).pick i = (M.iterate V hf t n).pick i := by
  induction n generalizing i with
  | zero => rw [iterate,iterate]
  | succ n ih =>
    rw [iterate,iterate]
    exact M.step_congr V hf face (fun _ lt ↦ ih (fun _ le ↦ face _ (le.trans lt.le)))

def schedule (s) := M.iterate V hf s (Fintype.card (WithBot ι) + 1)
def office (s) := M.desk V hf s (M.schedule V hf s)

lemma chosen (s i y) :
    (M.schedule V hf s).pick i y = (M.office V hf s i y).choice s := by
  have h := M.iter_stable V hf s (Nat.lt_succ_iff.mpr (card_le_univ (past i)))
  unfold office schedule
  nth_rw 1 [h]
  rw [iterate]
  rfl

lemma office_congr {s t : Stage r} {i}
    (face : ∀ a < i, s.face a = t.face a) (y) :
    M.office V hf s i y = M.office V hf t i y :=
  M.desk_congr V hf face
    (fun _ lt ↦ M.iter_congr V hf _ (fun _ le ↦ face _ (le.trans_lt lt)))
    (fun _ _ ↦ rfl)

/-! ## Summable errors -/

def allowance (s i y) := ((M.office V hf s i y).err s + r.ε) + r.ε
def margin (s i) := 𝔼 y, M.allowance V hf s i y

lemma allowance_nonneg (s i y) : 0 ≤ M.allowance V hf s i y :=
  add_nonneg (add_nonneg (Desk.err_nonneg ..) r.ε_pos.le) r.ε_pos.le

lemma margin_nonneg (s i) : 0 ≤ M.margin V hf s i :=
  expect_nonneg (fun _ _ ↦ M.allowance_nonneg ..)

lemma margin_bound (i) : 𝔼 s, M.margin V hf s i ≤ 9*r.ε := by
  unfold margin allowance Desk.err
  rw [expect_comm]
  refine e_bound (fun y ↦ ?_)
  simp only [expect_add_distrib,Fintype.expect_const]
  suffices 𝔼 s, (r.k:ℝ)^(r.k+1) * (M.office V hf s i y).loss (s.face i) ≤ r.ε by linarith
  let plug (s : Stage r) (l : r.Face) : Stage r := ⟨Function.update s.face i l⟩
  rw [← e_resample _ (fun s ↦ s.face i) plug (fun _ _ ↦ by simp [plug])]
  refine e_bound (fun s ↦ ?_)
  have same (l) : M.office V hf (plug s l) i y = M.office V hf s i y :=
    M.office_congr V hf (fun _ lt ↦ Function.update_of_ne lt.ne ..) _
  simp_rw [same]
  rw [← mul_expect]
  calc
    _ ≤ (r.k:ℝ)^(r.k+1) * (1 / r.turns) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
      simpa only [plug,Function.update_self] using
        div_le_div_of_nonneg_right (M.office V hf s i y).sum_loss (Nat.cast_nonneg r.turns)
    _ ≤ _ := by
      rw [mul_one_div, Round.ε,
        div_le_div_iff₀ (by exact_mod_cast NeZero.pos _) (by exact_mod_cast r.k_pos),
        ← pow_succ,one_mul,Round.turns,Nat.cast_pow]
      exact pow_le_pow_right₀ (by exact_mod_cast r.k_pos) (by omega)

/-! ## Passing the office -/

namespace Trial
variable {M} (u : M.Trial) (s : Stage r)

local notation "P" => M.schedule V hf s
local notation "D" => M.office V hf s

lemma node_next (i y l z) :
    (((u.atAge y).plug i l z).node V s (P) (insert i (past i))).toChord =
      ((D i y).station u).visit (M.ref s ((D i y).small s) l.2.2)
        (Iic l.2.1) (u.see i l.1) z := by
  let v := (u.atAge y).plug i l z
  rw [node,Trail.node_step,← node,node_plug]
  have site : (v.trail s (P)).site i = z := by
    change ((u.atAge y).plug i l z).site i = _; rw [site_plug,Function.update_self]
  rw [site]
  dsimp only [trail]
  rw [site_plug,seed_plug,blocks_plug,bin_plug,Function.update_self,
    Function.update_self,Function.update_self,
    M.key_congr _ ((D i y).small s) _ rfl
      (((u.atAge y).pick_plug s (P) i l z le_rfl).trans (M.chosen V hf s i y))]
  rfl

/-- Weighted value along canonical path. -/
def load (F) := u.weight * (u.node V s (P) F).value f
def jump (i) := u.load V hf s (insert i (past i)) - u.load V hf s (past i)

lemma final_nonneg : 0 ≤ u.load V hf s univ :=
  let h := u.ok s (P)
  mul_nonneg u.weight_nonneg
    (Chord.value_bounds (h.le V) (h.node_len_pos V initial_univ) hf).1

lemma rise (i y l z) :
    ((u.atAge y).plug i l z).jump V hf s i =
      ind (M.Old (Set.Ioi i) y) *
        (cap (M.room y i) (M.upper z.2) *
          (D i y).gain s (fun v ↦ v.see i l.1) u l.2.1 l.2.2 z) := by
  rw [jump,load,load,← mul_sub,node_next,node_plug,weight_cap _ i,
    rest_plug,intercept_plug,site_plug,Function.update_self,bin_plug,rest_iff,ind_and,Desk.gain,
    mul_comm (ind _) (ind _)]
  simp only [mul_assoc]
  rw [mul_left_comm (ind (z ∈ _)),mul_left_comm (ind (M.Active ..))]
  rfl

end Trial

variable (s : Stage r)

lemma rise_bound (i y) :
    𝔼 u : M.Trial, 𝔼 l, 𝔼 z, ((u.atAge y).plug i l z).jump V hf s i ≤ M.allowance V hf s i y := by
  simp_rw [Trial.rise,← mul_expect,e_prod (α:=r.Bin) (β:=r.Bin × Shuffle r i),
    e_prod (α:=r.Bin) (β:=Shuffle r i)]
  rw [expect_comm]
  refine (mul_le_mul_of_nonneg_left (e_bound fun q ↦
    (M.office V hf s i y).estimate s (fun v ↦ v.see i q)
      (fun h _ _ ↦ (_root_.ite_eq_left h).trans (_root_.ite_eq_left h).symm) (M.room_le y i)) (ind_nonneg _)).trans ?_
  exact mul_le_of_le_one_left (M.allowance_nonneg ..) (ind_le _)

def balance (F) := 𝔼 u : M.Trial, u.load V hf s F

lemma increment (i) :
    M.balance V hf s (insert i (past i)) - M.balance V hf s (past i) ≤ M.margin V hf s i := by
  rw [balance,balance,← expect_sub_distrib,Trial.resample i,Trial.sampleAge]
  exact expect_le_expect (fun y _ ↦ M.rise_bound V hf s i y)

omit hf in
lemma e_trial (g : M.Trial → ℝ) :
    𝔼 u, g u = 𝔼 b, 𝔼 k, 𝔼 e, 𝔼 x, g (b,k,e,x) := by
  simp only [Trial,e_prod (α:=r.Bin),e_prod (α:=Blocks r),e_prod (α:=Seed r)]

omit hf in
lemma weight_mean : (𝔼 u : M.Trial, u.weight) ≤ M.μ / 2 := by
  rw [M.e_trial]
  refine e_bound (fun b ↦ e_bound (fun _ ↦ e_bound (fun _ ↦ ?_)))
  rw [← M.e_band_ξ b 0]
  exact expect_le_expect (fun x _ ↦
    mul_le_mul_of_nonneg_right (ind_mono (fun h ↦ Central.band h 0)) (M.ξ_nonneg _))

lemma balance_empty :
    M.balance V hf s ∅ ≤ M.μ / 2 * (f.trace / size (⊤:X)) := by
  have tr : 0 ≤ f.trace := by
    rw [← charge_top,← charge_bot f]
    exact hf.mono bot_le
  have root : (Slab.root V).value f = f.trace / size (⊤:X) := by
    simp [Slab.root,Chord.value,Chord.len,charge_top,charge_bot]
  simp only [balance,Trial.load,Trial.node,Trail.node_empty,root]
  rw [← expect_mul]
  exact mul_le_mul_of_nonneg_right M.weight_mean (div_nonneg tr V.good.mass.le)

lemma balance_le :
    M.balance V hf s univ ≤ M.μ / 2 * (f.trace / size (⊤:X)) + ∑ i, M.margin V hf s i := by
  rw [← sub_le_iff_le_add']
  apply le_trans (sub_le_sub le_rfl (M.balance_empty V hf s))
  rw [← telescope]
  exact sum_le_sum (fun i _ ↦ M.increment V hf s i)

/-! ## Credit to each bin and block tuple -/

variable [M.Sharp] (p : Page (M.game s (M.schedule V hf s)))

local notation "P" => M.schedule V hf s

def share (b : r.Bin) (k : Blocks r) (e : Seed r) :=
  𝔼 x, Trial.load (M:=M) V hf (b,k,e,x) s univ

/-- Credit to this bin and block tuple, for this test on this stage. -/
def credit (b : r.Bin) (k : Blocks r) :=
  min 1 (2 / M.μ * ((𝔼 e, M.share V hf s b k e) + (r.D+1) * r.ε))

lemma central_target {e d}
    (h : ∀ i y, (M.plan s (P) e p y i).roster =
      M.ref s ((P).byTime i y) (d i)) {x} (hx : M.Central p.bin x) :
    M.target s (P) e p x = Trial.trail (p.bin,p.blocks,d,x) s (P) := by
  refine Trail.ext rfl (funext fun i ↦ ?_)
  rw [M.target_active s (P) e p (hx.active i),
    (M.plan s (P) e p x.1 i).target_central _ (hx i),h]
  rfl

omit hf in
lemma multiplier_nonneg : 0 ≤ 2 / M.μ := div_nonneg (by norm_num) M.μ_pos.le

lemma page_le {e d}
    (h : ∀ i y, (M.plan s (P) e p y i).roster =
      M.ref s ((P).byTime i y) (d i)) (c : r.Cell) :
    (M.scene V s (P) e p).Q (M.slope s) c f ≤
      2 / M.μ * (M.share V hf s p.bin p.blocks d + (r.D+1) * r.ε) := by
  rw [M.Q_eq,share]
  refine mul_le_mul_of_nonneg_left ?_ M.multiplier_nonneg
  apply le_trans _ (add_le_add le_rfl (M.central_loss p.bin c))
  rw [← expect_add_distrib]
  apply expect_le_expect; intro x _
  rw [Trial.load,Trial.weight]
  dsimp only [Trial.bin,Trial.pixel]
  by_cases hx : M.Central p.bin x
  · rw [ind_yes hx,ind_yes (hx.band c),endChord,M.central_target V hf s p h hx]
    exact le_add_of_nonneg_right (ind_nonneg _)
  rw [ind_no hx,zero_mul,zero_mul,zero_add]
  by_cases hb : M.Band p.bin c x
  · rw [ind_yes hb,ind_yes (And.intro hb hx),one_mul]
    have b := Chord.value_bounds (M.end_le V s (P) e p x) (M.end_len ..) hf
    exact (mul_le_of_le_one_left b.1 (M.ξ_le _)).trans b.2
  rw [ind_no hb,zero_mul,zero_mul]
  exact ind_nonneg _

lemma credit_page (c : r.Cell) :
    𝔼 e, (M.scene V s (P) e p).Q (M.slope s) c f ≤ M.credit V hf s p.bin p.blocks := by
  apply le_min
  · exact e_bound (fun e ↦ M.Q_bound V s (P) e p c hf)
  obtain ⟨σ,h⟩ := M.realize s (P) p
  refine (expect_le_expect (fun e _ ↦ M.page_le V hf s p (h e) c)).trans ?_
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const,
    Fintype.expect_equiv σ _ (M.share V hf s p.bin p.blocks) (fun _ ↦ rfl)]

lemma credit_ok : (M.issue V s (P)).Credit f (M.credit V hf s) where
  nonneg b k := le_min zero_le_one (mul_nonneg M.multiplier_nonneg (add_nonneg
    (expect_nonneg (fun _ _ ↦ expect_nonneg (fun _ _ ↦ Trial.final_nonneg V hf _ s)))
    (mul_nonneg (by positivity) r.ε_pos.le)))
  le_one _ _ := min_le_left ..
  le p c := M.credit_page V hf s p c

omit hf in
lemma slack_cost :
    2 / M.μ * (r.D * (9 * r.ε) + (r.D+1) * r.ε) ≤ r.slack := by
  have : 0 < FACT r := by linarith [one_fact r]
  have := r.ε_pos
  calc
    _ ≤ (4 * FACT r) * (10 * FACT r * r.ε) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · rw [div_le_iff₀ M.μ_pos]; linarith [M.one_μ]
      · nlinarith [D_fact r]
    _ ≤ _ := by rw [slack_eq]; linear_combination 9960 * (FACT r)^2 * (le_of_lt r.ε_pos)

lemma credit_le :
    max ((𝔼 b, 𝔼 k, M.credit V hf s b k) - f.trace / size (⊤:X)) 0 ≤
      2 / M.μ * ((∑ i, M.margin V hf s i) + (r.D+1) * r.ε) := by
  refine max_le (sub_le_iff_le_add'.mpr ?_) (mul_nonneg M.multiplier_nonneg (add_nonneg
    (sum_nonneg (fun _ _ ↦ M.margin_nonneg ..)) (mul_nonneg (by positivity) r.ε_pos.le)))
  calc
    _ ≤ 𝔼 b, 𝔼 k,
        2 / M.μ * ((𝔼 e, M.share V hf s b k e) + (r.D+1) * r.ε) :=
      expect_le_expect (fun _ _ ↦ expect_le_expect (fun _ _ ↦ min_le_right ..))
    _ = 2 / M.μ * (M.balance V hf s univ + (r.D+1) * r.ε) := by
      simp only [← mul_expect,expect_add_distrib,Fintype.expect_const,balance,M.e_trial,share]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (add_le_add (M.balance_le V hf s) le_rfl)
        M.multiplier_nonneg).trans ?_
      rw [add_assoc,mul_add,← mul_assoc,show 2 / M.μ * (M.μ / 2) = 1 by
        field_simp [M.μ_pos.ne'], one_mul]

lemma excess_le :
    𝔼 s, max ((𝔼 b, 𝔼 k, M.credit V hf s b k) - f.trace / size (⊤:X)) 0 ≤ r.slack := by
  refine (expect_le_expect (fun s _ ↦ M.credit_le V hf s)).trans (le_trans ?_ M.slack_cost)
  rw [← mul_expect,expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) M.multiplier_nonneg
  refine (sum_le_sum (fun i _ ↦ M.margin_bound V hf i)).trans ?_
  rw [sum_const,card_univ,card_ax r,nsmul_eq_mul]

end Mesh
end BSD.H.Restrict.Geo

/-! ## Assembly -/

namespace BSD.H.Restrict.Round

open P2 SharedCat Primary
open Geo

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]

/-- With a suitable round and layout inputs, one has a geometric game
certificate. `Accept` must include (the standardized scores for) the
initial small witnesses. -/
theorem certificateImpl
    {r : Round ι}
    {I : Ink ι} {g : Layout I X} {s : Showcase I}
    (hr : r.Ok) (hk : r.slack ≤ 1)
    (hg : g.Good r.W) (ht : r.tint = I.frac s.star)
    (qty : ∀ i, Showcase.qty ι r.N ≤ (s.low i).card)
    (inj : ∀ {c}, c ∈ s.star → ∀ i,
      Set.InjOn (fun l ↦ l c) (s.low i : Set (I.Paint i)))
    (diff : ∀ {c}, c ∈ s.star → ∀ i, ∀ l ∈ s.low i, s.high i c ≠ l c)
    {Accept : Stage r → Score X → Prop}
    (hA : ∀ (t : Stage r) (e : r.Band) (b j) (a : Blob I),
      s.Low a →
      a.B.x = r.nominal e + (r.center b j - 1/2) * t.ℓ →
      a.B.len = t.ℓ →
      a.B.h = t.h →
      a.k = (fun i : ι => (t.v i)⁻¹) →
      Accept t ((g.simplex a).scale t.σ⁻¹)) :
    r.Certificate Accept := by
  let labels (i : ι) : Label r i ↪ ↥(s.low i) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact qty i))
  let V : Venue r I X := {
    g := g
    good := hg
    tint := s.star
    tint_eq := ht
    paint i l := l.elim (s.high i) (fun k ↦ labels i k)
    inj hc i := by
      rintro (_|l) (_|k) h
      · rfl
      · exact (diff hc i _ (labels i k).2 h).elim
      · exact (diff hc i _ (labels i l).2 h.symm).elim
      · exact congrArg some ((labels i).injective
          (Subtype.ext (inj hc i (labels i l).2 (labels i k).2 h))) }
  have acc (t) (a : Address r) : Accept t ((V.film t a).scale t.σ⁻¹) := by
    obtain ⟨M,_⟩ := mesh_exists hr hk 0
    have p := M.band_placed t (a.label ⊥) a.bin a.center
    exact hA t (a.label ⊥) a.bin a.center (V.blob t a)
      ⟨rfl,fun i ↦ (labels i (a.label i)).2⟩
      p.x (p.len.trans (by rw [strip_len,one_mul])) (p.h.trans (mul_one _)) rfl
  intro δ hδ
  obtain ⟨M,sharp,approx⟩ := Mesh.focused V hr hk Accept acc δ hδ
  intro f low high
  let hf : UnitCost f := ⟨low,high⟩
  exact ⟨fun s ↦ M.issue V s (M.schedule V hf s), M.credit V hf,
    fun s ↦ M.issue_ok V s _ (approx s), fun s ↦ M.credit_ok V hf s, M.excess_le V hf⟩

end BSD.H.Restrict.Round

end OAI.NumberTheory.BirchSwinnertonDyer
