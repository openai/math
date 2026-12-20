module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Upgrade
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Task
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Placed
import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Const
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Returning saturation limits
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open C08.Approx Sheet Map.UPLink Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

namespace Upgrade

variable [UPTheory] {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [C.Ab] [C.Complete] [C.FullScale] [C.Sat] (U : Ultrafilter ℕ) [FreeUl U]
set_option linter.unusedSectionVars false

def seq (i : ℕ) := 1 / ((i : ℝ) + 1)

theorem pos (i : ℕ) : 0 < seq i := by unfold seq; positivity

theorem lim : Tendsto seq U (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (FreeUl.le_atTop U)

variable {U}

theorem one {r : C.Ret U} (l : r.φ.UPLink) {c : ℝ}
    (h : ∀ i, (l.src i).rk = c) : l.tgt.rk = c :=
  tendsto_nhds_unique l.rk (by simp_rw [h]; exact tendsto_const_nhds)

def link (r : C.Ret U) (X : ℕ → C.Ob) {c : ℝ}
    (h : ∀ i, (X i).rk = c) : r.φ.UPLink :=
  r.φ.upLink ⟨c, .of_forall fun i => (h i).le⟩


/-! ### Tail objects -/

section tail

variable (E : ℕ → C.Ob)

def cost : ℕ → ℝ
  | 0 => 1
  | i+1 => cost i / (E i).rk

def tailAt (n i : ℕ) : C.Ob :=
  if _ : i < n then E i * tailAt n (i+1) else C.scaler (cost E i)
termination_by n - i

theorem cost_pos (h : ∀ i, 0 < (E i).rk) (i : ℕ) : 0 < cost E i := by
  induction i with
  | zero => simp [cost]
  | succ i ih => exact div_pos ih (h i)

theorem rk_tailAt (h : ∀ i, 0 < (E i).rk) (n i : ℕ) :
    (tailAt E n i).rk = cost E i := by
  rw [tailAt]
  split
  · rw [Ob.rk_mul, rk_tailAt h n (i+1), cost]
    exact mul_div_cancel₀ _ (h i).ne'
  · exact C.rk_scaler (cost_pos E h i).le
termination_by n - i

end tail

variable (U)
include U in
theorem tail : Tail C := by
  intro E h
  obtain ⟨r, hr⟩ := (returns_all fun i => eventually_fixed U (E i)).exists
  let t := fun i => link r (fun n => tailAt E n i) (fun n => rk_tailAt E h n i)
  refine ⟨fun i => (t i).tgt, ?_, ?_⟩
  · rw [one (t 0) (fun n => rk_tailAt E h n 0)]
    exact cost_pos E h 0
  intro i

  let m := r.link (hr i) * t (i+1)
  have he : ∀ᶠ n in (U : Filter ℕ), m.src n = (t i).src n := by
    filter_upwards [(eventually_gt_atTop i).filter_mono (FreeUl.le_atTop U)] with n hn
    change E i * _ = tailAt E n i
    rw [tailAt, dite_eq_left hn]; rfl
  exact ⟨_, (arr_cmp he).on, iso_cmp he⟩

/-! ### Amplified epi splitting -/

/-- A cut giving a section. -/
theorem of_cut {f : C.Arr} {X Y : C.Ob} {A : C.Cut} (hf : f :ₒ X ⟶ Y)
    (ha : A ≤ X.full)
    (h : len (A ⊓ f.ker) + (Y.rk - len (f.map A)) ≤ 0) :
    ∃ g : C.Arr, (g :ₒ Y ⟶ X) ∧ f ⊚ g = Y.id := by
  obtain ⟨rfl,rfl⟩ := hf
  let a := f.src.incl A
  have hna : 0 ≤ len (A ⊓ f.ker) := Sheet.Cut.len_nonneg _
  have hm : f.map A ≤ f.tgt.full := by wt
  have hnm : len (f.map A) ≤ f.tgt.rk := len_mono hm
  have hi : (f ⊚ a).Iso := by
    have he : len (f ⊚ a) = len (f.map A) := by
      change len (f ⊚ f.src.incl A).im = _
      rw [Arr.im_comp, Ob.im_incl ha]
    have ht : (f ⊚ a).tgt = f.tgt := by wt
    have hs : (f ⊚ a).src = f.src.sub A := by wt
    constructor
    · apply Arr.mono_of_le
      rw [hs, Ob.rk_sub ha, he]
      linarith [f.len_map_add ha]
    · apply Arr.epi_of_le
      rw [ht, he]
      linarith
  exact ⟨a ⊚ (f ⊚ a).inv, by wt, by rwₒ [← Arr.comp_assoc, hi.comp_inv]; simp⟩

include U in
theorem epiLift (h : ApproxSplit C) : EpiLift C := by
  have : C.Biexact := ProductLength.biexact
  intro f hf
  rcases le_or_gt f.src.rk 0 with hz|hp
  · have hi : f.Iso := hf.iso_of_le (hz.trans f.tgt.rk_nonneg)
    let g := f * (1 : C.Ob).id
    have hg : g.Iso := by wt
    exact ⟨1, g.inv, Ob.rk_one, by wt, by rw [hg.comp_inv]; simp [g]⟩
  obtain ⟨r,hr⟩ := (eventually_keeps U f).exists
  choose S hS A hA ha using fun n => h f hf hp (seq n) (pos n)
  let s := link r S hS
  let l := r.link hr.src * s
  let m := r.link hr.tgt * s
  have ha' : l.Cut A (l.cut A) := l.cut_self (.of_forall hA)
  have hg := hr.arr.mul (Arr.id s)
  have hlim := le_of_tendsto_of_tendsto'
    (((ha'.inf hg.ker).len).add (m.rk.sub (hg.map ha').len))
    ((lim U).mul l.rk)
    ha
  rw [zero_mul] at hlim
  obtain ⟨g,on,e⟩ := of_cut hg.on ha'.le_full hlim
  exact ⟨s.tgt,g,one s hS,on,e⟩

theorem splitEpi (h : EpiLift C) : SplitEpi C := by
  intro f hf
  obtain ⟨S,g,r,a⟩ := h f hf
  exact ⟨S, r.symm ▸ one_pos,g,a⟩

/-! ### Upgrading approximate commutation -/

variable {U}

theorem tracks_zero {r : C.Ret U} {l : r.φ.UPLink} {f d}
    (h : Tracks l f d) (e : ∀ i, len (f i).arr ≤ seq i * (l.src i).rk) : d = 0 := by
  have hr := le_of_tendsto_of_tendsto' h.arr.len ((lim U).mul l.rk) e
  rw [zero_mul] at hr
  apply Ob.Hom.ext
  simpa using Arr.len_eq_zero.mp (le_antisymm hr d.arr.len_nonneg)

theorem colComm {r : C.Ret U} (b y : r.φ.UPLink) {f d}
    (h : Tracks (b*b*y) f d) (e : ∀ i, LowComm (seq i) (b.src i) (y.src i) (f i)) :
    ColComm d := by
  have t := (Placed.test₁ b y).op h
  have u := (Placed.test₂ b y).op h
  exact sub_eq_zero.mp (tracks_zero ((t.mul u).sub (u.mul t)) e)

variable {G : Type} [MetricSpace G] [Group G] {ε : ℝ}
  {I J : Type} [Fintype I] [Fintype J] {k : I → G}
  {n : J ↪ ℕ} {v : J → G}

theorem reads {r : C.Ret U} (x s y : r.φ.UPLink) {p : ∀ i, I → ((x*x).src i).End} {q f d}
    (hp : ∀ l, Tracks (x*x) (fun i => p i l) (q l))
    (h : Tracks (x*s*(x*s)*y) f d)
    (e : ∀ i, Reads ε (x.src i) (p i) k n v (s.src i) (y.src i) (f i)) :
    Reads ε x.tgt q k n v s.tgt y.tgt d := by

  let cell := fun j => Finset.univ.filter (fun l => dist (k l) (v j) ≤ ε)
  have t (j : J) := ((h.sub (Tracks.natCast _ (n j))).arr.ker.inf
    ((Placed.ampTest x s y).op (Tracks.sum (cell j) hp)).arr.im).len
  exact le_of_tendsto_of_tendsto'
    ((x*s*(x*s)*y).rk.const_mul (1-ε))
    (tendsto_finsetSum Finset.univ fun j _ => t j)
    e


variable (U)
include U in
theorem exactComm (h : EpiLift C) (ac : ApproxComm C) : ExactComm C := by
  intro G _ _ _ bi ε e₀ e₁
  obtain ⟨δ,d,c⟩ := ac (splitEpi h) G bi.left bi.right ε e₀ e₁
  refine ⟨δ,d,?_⟩
  intro I _ _
  obtain ⟨α,a,c⟩ := c I
  refine ⟨α,a,?_⟩
  intro X p k hX hp hk
  obtain ⟨J,fJ,nJ,n,v,c⟩ := c X p k hX hp hk
  choose S H f sr hr read col₁ col₂ using fun i => c _ (pos i)
  obtain ⟨r,hx,hxx,hp⟩ := ((eventually_fixed U X).and ((eventually_fixed U (X*X)).and
    (returns_all fun l => eventually_keeps U (p l).arr))).exists
  let x := r.link hx
  have keep (l : I) : Tracks (x*x) (fun _ => p l) (p l) := by
    have z := (hp l).arr_on hxx hxx
    rw [r.link_mul hx hx hxx] at z
    exact z
  let s := link r S sr
  let y := link r H hr
  obtain ⟨d,t⟩ := Tracks.exists_op (x*s*(x*s)*y) f
  exact ⟨J,fJ,nJ,n,v,s.tgt,y.tgt,d,one s sr,one y hr,
    reads x s y keep t read, colComm (x*s) y t col₁,
    colComm (x*s) y ((Placed.revTest (x*s) y).op t) col₂⟩

end Upgrade


public theorem upgradeTask [UPTheory] [SplitTask] [CommTask] : UpgradeTask where
  upgrade := by
    intro C _ _ _ _ _ _ _ _ char
    have : C.Biexact := ProductLength.biexact
    have scale (r : ℝ) (h : 0 < r) := C.exists_rk_eq h.le
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    have epi := Upgrade.epiLift U (SplitTask.split C scale)
    exact ⟨Upgrade.tail U, epi, Upgrade.exactComm U epi (CommTask.approx C scale char)⟩

end OAI.NumberTheory.BSD.RADCOM.Split
