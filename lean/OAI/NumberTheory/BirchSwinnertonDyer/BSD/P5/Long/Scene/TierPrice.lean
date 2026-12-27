module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene.Rim

/-!
# Output dyadic prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene

open CategoryTheory P3.Stars P4
open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Rack
open Finset

variable {C : Type*} [Category* C] [Preadditive C]
  {s : Scene} {p : Page} {I J : Type} {K : I → Type}

namespace Draft
variable (d : s.Draft p J) (l : J → ℕ)

def target (i) := d.w.r (Function.extend d.leaf l (fun _ => 0) i)

def hire : s.roof.Work where
  r := d.target l
  pool := d.w.todo.filter (fun i => s.job (d.target l i) i)
  ne h _ := Path.fresh (mem_filter.mp h).1 _
  job h := (s.task _).job ((s.task_pool ..).mpr (mem_filter.mp h).2)

variable (b : s.Booth C)

lemma hire_one (j) :
    Links b.lift (d.reset b j (l j)) ((d.hire l).move b.Y (d.leaf j)) := by
  have e : d.target l (d.leaf j) = d.w.r (l j) := by
    rw [target,d.inj.extend_apply]
  have ok : d.leaf j ∈ (d.hire l).pool ↔
      d.leaf j ∈ (s.task (d.target l (d.leaf j))).pool := by
    rw [s.task_pool]; exact mem_filter.trans (and_iff_right (d.todo j))
  rw [reset,← e, Canopy.Work.move,Canopy.Work.back]
  have p := b.lift_reset (d.target l (d.leaf j)) (d.leaf j)
  rw [Canopy.Work.move,Canopy.Work.back] at p
  simp only [ok]
  exact p

lemma hired (L : Finset J) :
    Links b.lift (nprod L (fun j => d.reset b j (l j)))
      (nprod (L.image d.leaf) ((d.hire l).move b.Y)) := by
  rw [nprod_image ((d.hire l).move_comm b.laws) d.inj.injOn]
  exact Links.nprod fun _ _ => d.hire_one l b _

def options : ℕ → ℕ
  | 0 => 1
  | _+1 => 2

abbrev Index (n : ℕ) := d.Group n × Bool × Fin (options n)

def side (n) (i : d.Index n) := if i.2.1 then d.lo i.1 else d.hi i.1
def head (n) (i : d.Index n) :=
  (if i.2.2.val = 0 then d.lo i.1 else d.t.rep (n-1) (d.lo i.1)) + 2
def positive (n) (i : d.Index n) := i.2.1 == (i.2.2.val == 0)

def term (j n) (i : d.Index n) :=
  d.keep b j (d.side n i) * d.reset b j (d.head n i)

def signed (j n) (i : d.Index n) :=
  if d.positive n i then d.term b j n i else -d.term b j n i

lemma group (j n) :
    d.gap b j n = ∑ i, d.signed b j n i := by
  rw [d.nodes,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro g _
  rw [Fintype.sum_prod_type,Fintype.sum_bool,node]
  cases n with
  | zero =>
    erw [Fin.sum_univ_one, Fin.sum_univ_one]
    rw [charge,sub_mul,sub_eq_add_neg]
    rfl
  | succ n =>
    erw [Fin.sum_univ_two, Fin.sum_univ_two]
    have expand (a b' x y : b.Op) :
        (a-b') * (x-y) = (a*x + -(a*y)) + (-(b'*x) + b'*y) := by
      rw [sub_mul,mul_sub,mul_sub]; abel
    rw [charge,expand]
    rfl

variable [Fintype J] (m : J → ℕ)

abbrev Plan := ∀ j, d.Index (m j)

def item (i : d.Plan m) := nprod univ (fun j => d.term b j (m j) (i j)) * d.cut b
def checked (i : d.Plan m) := nprod univ (fun j => d.signed b j (m j) (i j)) * d.cut b

lemma pm (i) :
    d.checked b m i = d.item b m i ∨ d.checked b m i = -d.item b m i := by
  exact Grades.signed_pm _ (fun j => d.term b j (m j) (i j)) (fun j => d.positive _ (i j))

lemma all [DecidableEq J] :
    (d.plan b).band m = ∑ i, d.checked b m i := by
  rw [band_eq]
  simp_rw [d.group b]
  rw [nprod_sum,Finset.sum_mul]
  rfl

lemma count [DecidableEq J] {B : ℝ} (nn : 0 ≤ B) (h : d.k ≤ B * pace s.g.T) :
    Fintype.card (d.Plan m) ≤ ((1+B)*4)^Fintype.card J * 2^Grades.total m := by
  simp only [Plan,Index,Fintype.card_pi,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_prod,Nat.cast_mul,Nat.cast_ofNat]
  rw [Grades.total, ← card_univ, ← prod_const, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]

  refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  rw [mul_right_comm (1+B)]
  gcongr
  · exact s.counts nn ((Nat.cast_le.mpr (Nat.sub_le ..)).trans h) _
  · cases m j <;> norm_num [options]


end Draft

variable [RankCat C] [Price C] {g : Studio I C}

lemma Studio.sign {x y : ∀ i, (g.b i).Op}
    (h : g.Top x) (pm : ∀ i, y i = x i ∨ y i = -x i) : g.Top y := by
  classical
  refine (h.ite h.neg (fun i => y i = x i)).congr fun i => ?_
  split
  · exact Eq.symm ‹_›
  · exact ((pm i).resolve_left ‹_›).symm

namespace Run

variable (w : Run g p K)

def ready (l : ∀ i, K i → ℕ) :
    Ready (fun i => (w.d i).hire (l i)) :=
  ⟨g.m,wet_ctl _, some .probeHead,.probeTail,
    fun _ _ _ => proper_hinge ..,fun _ _ _ => proper_wing ..⟩

lemma resets [RankAdd C] (l : ∀ i, K i → ℕ) (L : ∀ i, Finset (K i)) :
    g.Top (fun i => nprod (L i) (fun j => (w.d i).reset (g.b i) j (l i j))) :=
  harvest g.m ((w.ready l).move_all g.q _) (fun i => (w.d i).hired ..)

variable [∀ i, Fintype (K i)]

include w in
lemma leaves : Lin g.T (fun i => Fintype.card (K i)) := by
  simpa using w.card (fun _ => univ)

omit [∀ i, Fintype (K i)] in
lemma final (j : ∀ i, K i) :
    g.Top (fun i => (w.d i).final (g.b i) (j i)) := by
  let v : (Σ i, (w.d i).Slot) → I := Sigma.fst
  let n (z : Σ i, (w.d i).Slot) := z.2.val
  have h := (((w.via v).keep (fun z => j z.1) n).sub
    ((w.via v).keep (fun z => j z.1) (fun z => n z + 1))).mul
    ((g.via v).reset (fun z => (w.d z.1).w.r (n z + 2)) (fun z => (w.d z.1).leaf (j z.1)))
  refine (g.sum (f:=fun i n => (w.d i).interval (g.b i) (j i) n *
    (w.d i).reset (g.b i) (j i) (n.val+2)) ?_ (h.classy _)).congr fun i => (Draft.exact_sum ..).symm
  refine w.short.lin.poly.expLin.of_le' fun i => ?_
  rw [Nat.abs_cast,Fintype.card_fin]
  exact Nat.cast_le.mpr (Nat.sub_le ..)

lemma mild :
    Mild g.T (fun i => ((w.d i).plan (g.b i)).full) := by
  have h := Affordable.nprod_paid (T:=g.T) (F:=fun i => (w.d i).final (g.b i))
    ((w.via Sigma.fst).final (fun i => i.2)).mild (fun _ => univ)
  simp only [card_univ] at h
  exact (w.mask.mild.comp (h.mild w.leaves.poly)).congr fun _ => (Draft.full ..).symm

variable [RankAdd C] (m : ∀ i, K i → ℕ)

lemma item (u : ∀ i, (w.d i).Plan (m i)) :
    g.Top (fun i => (w.d i).checked (g.b i) (m i) (u i)) := by
  refine Studio.sign ?_ fun i => (w.d i).pm _ _ (u i)
  exact ((w.keeps (fun i j => (w.d i).side _ (u i j)) (fun _ => univ)).mul
    (w.resets (fun i j => (w.d i).head _ (u i j)) (fun _ => univ))).congr fun i =>
      ((w.d i).split _ (fun _ => (w.d i).local_keep _ _ _) (fun _ => (w.d i).local_reset _ _ _)).symm

lemma band (small : Lin g.T (fun i => Grades.total (m i))) :
    g.Top (fun i => ((w.d i).plan (g.b i)).band (m i)) := by
  classical
  let v : (Σ i, (w.d i).Plan (m i)) → I := Sigma.fst
  refine (g.sum (f:=fun i => (w.d i).checked (g.b i) (m i)) ?_
    ((w.via v).item _ (fun i => i.2))).congr fun i =>
      ((w.d i).all _ _).symm
  obtain ⟨B,b,h⟩ := w.short.lin
  refine ((expLin_pow w.leaves ((1+B)*4)).mul (expLin_pow small 2)).of_le' fun i => ?_
  rw [Nat.abs_cast]
  exact (w.d i).count _ b ((le_abs_self _).trans (h i))

lemma full :
    g.Top (fun i => ((w.d i).plan (g.b i)).full) := by
  refine Classy.of_approx w.mild fun L => ?_
  have bound i m := (w.d i).rank (g.b i) (g.q.here.cube i) m
  obtain ⟨U,fin,d,count,sum,err⟩ := Grades.compression
    (base:=g.cap) (fun i => (w.d i).plan (g.b i)) w.leaves _ (by intro; positivity)
    (expLin_pow w.leaves 14000000)
    (fun i m h => by rw [abs_of_nonneg (show 0 ≤ g.cap i from RankCat.rk_nonneg _)]; exact bound i m h) L
  exact ⟨_,g.sum (f:=fun i k => ((w.d i).plan (g.b i)).band (d ⟨i,k⟩)) count
    ((w.via Sigma.fst).band d sum),err⟩

lemma dock :
    g.Top (fun i => nprod univ ((w.d i).final (g.b i)) * (w.d i).cut (g.b i)) :=
  w.full.congr fun _ => Draft.full ..

end Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Scene
