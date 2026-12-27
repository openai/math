module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R.Flows.Rigidity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L
open Common Hodge Filter R Cyc WeilGroup
open scoped Pointwise

variable {p : Nat.Primes}


/-!
# The limit cell

Depth-regularized reduced product (along a countably incomplete filter), separating
for the noise topology. We use a diagonal selection lemma for saturation. The limit
has closed lattice images and strengthens eventual, approximate bounds to exact ones.
-/

variable {ι : Type*} (l : Filter ι)

/-- We only need the filter to admit a sequence of events decreasing to empty. -/
def Recedes : Prop := ∃ n : ι → ℕ, Tendsto n l atTop

private theorem diagonal (hl : Recedes l) {X : ι → Type*} [∀ i, Nonempty (X i)]
    {P : ℕ → (i : ι) → X i → Prop}
    (mono : ∀ {n m}, n ≤ m → ∀ {i x}, P m i x → P n i x)
    (h : ∀ n, ∀ᶠ i in l, ∃ x, P n i x) :
    ∃ x : ∀ i, X i, ∀ n, ∀ᶠ i in l, P n i (x i) := by
  classical
  obtain ⟨b,hb⟩ := hl
  let n i := Nat.findGreatest (fun m => ∃ x, P m i x) (b i)
  refine ⟨fun i => Classical.epsilon (P (n i) i), fun m => ?_⟩
  filter_upwards [h m, hb.eventually (eventually_ge_atTop m)] with i hi hm
  exact mono (Nat.le_findGreatest hm hi : m ≤ n i)
    (Classical.epsilon_spec (Nat.findGreatest_spec (P := fun m => ∃ x, P m i x) hm hi))

variable (C : ι → Cell p)

abbrev Series := ∀ i, (C i).M

def tail (u : ℝ → ∀ i, Submodule (Ax p) (C i).M) (P : ℝ → Prop) :
    Submodule (Ax p) (Series C) where
  carrier := {x | ∀ d, P d → ∀ᶠ i in l, x i ∈ u d i}
  zero_mem' := fun _ _ => Eventually.of_forall fun _ => Submodule.zero_mem _
  add_mem' hx hy _ hd := (hx _ hd).mp <| (hy _ hd).mono fun _ b a =>
    Submodule.add_mem _ a b
  smul_mem' c _ hx _ hd := (hx _ hd).mono fun _ => Submodule.smul_mem _ c

def noise := tail l C (fun d i => (C i).E d) (fun _ => True)

def horizon : Cell p where
  M := Series C ⧸ noise l C
  xt d := (tail l C (fun d i => (C i).xt d) (· < d)).map (noise l C).mkQ
  yt d := (tail l C (fun d i => (C i).yt d) (· < d)).map (noise l C).mkQ
  xanti _ _ h := Submodule.map_mono fun _ hx _ hd => hx _ (hd.trans_le h)
  yanti _ _ h := Submodule.map_mono fun _ hx _ hd => hx _ (hd.trans_le h)

def limit : Series C →ₗ[Ax p] (horizon l C).M := (noise l C).mkQ

theorem limit_surj : Function.Surjective (limit l C) := Submodule.mkQ_surjective _

variable {l C}

def HasDepth (l : Filter ι) (x : Series C) (a b : ℝ) : Prop :=
  ∀ c < a, ∀ d < b, ∀ᶠ i in l, x i ∈ (C i).L c d

variable {a b : ℝ} {x : Series C}

theorem limit_zero :
    limit l C x = 0 ↔ ∀ D, ∀ᶠ i in l, x i ∈ (C i).E D :=
  (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h D => h D trivial, fun h D _ => h D⟩

theorem HasDepth.mem (h : HasDepth l x a b) :
    limit l C x ∈ (horizon l C).L a b := by
  obtain ⟨c,hc⟩ := exists_lt a
  obtain ⟨d,hd⟩ := exists_lt b
  refine ⟨⟨x, fun e he => ?_, rfl⟩, ⟨x, fun e he => ?_, rfl⟩⟩
  · exact (h e he d hd).mono fun _ hi => hi.1
  · exact (h c hc e he).mono fun _ hi => hi.2

private theorem approx_noise {D d} (h : limit l C x ∈ (horizon l C).E D) (lt : d < D) :
    ∀ᶠ i in l, x i ∈ (C i).E d := by
  obtain ⟨_,⟨y,hy,rfl⟩, _,⟨z,hz,rfl⟩,e⟩ := Submodule.mem_sup.mp h
  have : limit l C (x - (y + z)) = 0 := by rw [map_sub, map_add, sub_eq_zero]; exact e.symm
  filter_upwards [limit_zero.mp this d, hy d lt, hz d lt] with i hi hyi hzi
  rw [← sub_add_cancel (x i) (y i + z i)]
  exact Submodule.add_mem _ hi (Submodule.add_mem_sup hyi hzi)

variable (hl : Recedes l)
include hl

/-- A lattice element admits a representative simultaneously realizing the two depths. -/
theorem representative {x} (h : x ∈ (horizon l C).L a b) :
    ∃ y, HasDepth l y a b ∧ limit l C y = x := by
  obtain ⟨⟨y,hy,rfl⟩,⟨z,hz,h⟩⟩ := h
  have : limit l C (y-z) = 0 := by rw [map_sub, sub_eq_zero]; exact h.symm
  obtain ⟨w, hw⟩ := diagonal l hl
    (P := fun n i u => y i - u ∈ (C i).xt n ∧ u - z i ∈ (C i).yt n)
    (fun h i _ hu => ⟨(C i).xanti (by exact_mod_cast h) hu.1,
      (C i).yanti (by exact_mod_cast h) hu.2⟩) (fun n => (limit_zero.mp this n).mono fun i hi => by
          obtain ⟨r,hr,s,hs,e⟩ := Submodule.mem_sup.mp hi
          change r + s = y i - z i at e
          exact ⟨y i - r, by simpa using hr, by rwa [sub_right_comm, ← e, add_sub_cancel_left]⟩)
  refine ⟨w, fun c hc d hd => ?_, ?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_ge (max c d)
    filter_upwards [hw n, hy c hc, hz d hd] with i hi hyi hzi
    rw [max_le_iff] at hn
    constructor
    · simpa using Submodule.sub_mem _ hyi ((C i).xanti hn.1 hi.1)
    · simpa using Submodule.add_mem _ ((C i).yanti hn.2 hi.2) hzi
  · change _ = limit l C y
    rw [eq_comm, ← sub_eq_zero, ← map_sub, limit_zero]
    intro D
    obtain ⟨n,hn⟩ := exists_nat_ge D
    exact (hw n).mono fun i hi => Submodule.mem_sup_left ((C i).xanti hn hi.1)

/-- Saturation: recognize a scalar image at depth by strict-depth approximations. -/
theorem in_image_of {z : Ax p}
    (h : ∀ c < a, ∀ d < b, ∀ D, ∀ᶠ i in l, x i ∈ z • (C i).L c d ⊔ (C i).E D) :
    limit l C x ∈ z • (horizon l C).L a b := by
  obtain ⟨u,um,ul,ut⟩ := exists_seq_strictMono_tendsto a
  obtain ⟨w,wm,wl,wt⟩ := exists_seq_strictMono_tendsto b
  obtain ⟨y,hy⟩ := diagonal l hl
    (P := fun n i t => t ∈ (C i).L (u n) (w n) ∧ x i - z • t ∈ (C i).E n)
    (fun k i _ ht => ⟨(C i).Lanti (um.monotone k) (wm.monotone k) ht.1,
      (C i).Eanti (by exact_mod_cast k) ht.2⟩) (fun n =>
        (h _ (ul n) _ (wl n) n).mono fun i hi => by
          obtain ⟨s,hs,t,ht,e⟩ := Submodule.mem_sup.mp hi
          obtain ⟨y,hy,rfl⟩ := in_image.mp hs
          exact ⟨y,hy,by simpa [← e] using ht⟩)
  refine in_image.mpr ⟨limit l C y, HasDepth.mem (fun c hc d hd => ?_), ?_⟩
  · obtain ⟨n, cu, dw⟩ := (((tendsto_order.mp ut).1 c hc).and ((tendsto_order.mp wt).1 d hd)).exists
    exact (hy n).mono fun i hi => (C i).Lanti cu.le dw.le hi.1
  · rw [eq_comm, ← map_smul, ← sub_eq_zero, ← map_sub, limit_zero]
    intro D
    obtain ⟨n,hn⟩ := exists_nat_ge D
    exact (hy n).mono fun i hi => (C i).Eanti hn hi.2

omit hl

structure Translation (l : Filter ι) (C : ι → Cell p) (z : Ax p) (u w : ℝ) : Prop where
  push {a b c d} (ha : c < a + u) (hb : d < b + w) :
    ∀ᶠ i in l, z • (C i).L a b ≤ (C i).L c d
  lift {a b c d} (ha : a + u < c) (hb : b + w < d) (D : ℝ) :
    ∀ᶠ i in l, (C i).L c d ≤ z • (C i).L a b ⊔ (C i).E D
  pull (D : ℝ) : ∃ D', ∀ᶠ i in l, ∀ x, z • x ∈ (C i).E D' → x ∈ (C i).E D

structure Stable (l : Filter ι) (C : ι → Cell p) : Prop where
  x {a : TiltInt p} {r : ℝ} (h : v a = ↑r) : Translation l C (X a) r 0
  y {a : TiltInt p} {r : ℝ} (h : v a = ↑r) : Translation l C (Y a) 0 r

variable {z : Ax p} {u w : ℝ}

theorem Translation.injective (h : Translation l C z u w) :
    Function.Injective (fun x : (horizon l C).M => z • x) := by
  intro x y e
  change z • x = z • y at e
  obtain ⟨t,ht⟩ := limit_surj l C (x - y)
  have h0 : limit l C (z • t) = 0 := by rw [map_smul, ht, smul_sub, e, sub_self]
  rw [← sub_eq_zero, ← ht, limit_zero]
  intro D
  obtain ⟨D',hd⟩ := h.pull D
  filter_upwards [hd, limit_zero.mp h0 D'] with i hi he
  exact hi _ he

include hl

theorem Translation.lat (h : Translation l C z u w) (a b) :
    z • (horizon l C).L a b = (horizon l C).L (a+u) (b+w) := by
  apply le_antisymm
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := in_image.mp ht
    obtain ⟨x,hx,rfl⟩ := representative hl hy
    rw [← map_smul]
    apply HasDepth.mem
    intro c hc d hd
    rw [← sub_lt_iff_lt_add] at hc hd
    obtain ⟨r,cr,ra⟩ := exists_between hc
    obtain ⟨s,ds,sb⟩ := exists_between hd
    rw [sub_lt_iff_lt_add] at cr ds
    filter_upwards [hx r ra s sb, h.push cr ds] with i hi he
    exact he (in_image.mpr ⟨_,hi,rfl⟩)
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := representative hl ht
    apply in_image_of hl
    intro c hc d hd D
    obtain ⟨r,cr,ra⟩ := exists_between (add_lt_add_left hc u)
    obtain ⟨s,ds,sb⟩ := exists_between (add_lt_add_left hd w)
    filter_upwards [hx r ra s sb, h.lift cr ds D] with i hi he
    exact he hi

theorem Stable.complete (h : Stable l C) : (horizon l C).Complete where
  sep {x} hx := by
    obtain ⟨t,rfl⟩ := limit_surj l C x
    exact limit_zero.mpr fun D => approx_noise (hx _) (lt_add_one D)
  closed {x z a b} hx := by
    obtain ⟨t,rfl⟩ := limit_surj l C x
    apply in_image_of hl
    intro c hc d hd D
    obtain ⟨_,hy0,w,hw,e⟩ := Submodule.mem_sup.mp (hx (D+1))
    obtain ⟨y,hy,rfl⟩ := in_image.mp hy0
    obtain ⟨s,hs,rfl⟩ := representative hl hy
    have : limit l C (t - z • s) ∈ (horizon l C).E (D+1) := by
      rwa [map_sub,map_smul,← e,add_sub_cancel_left]
    filter_upwards [hs _ hc _ hd, approx_noise this (lt_add_one D)] with i hi he
    exact Submodule.mem_sup.mpr ⟨_, in_image.mpr ⟨_,hi,rfl⟩, _, he, add_sub_cancel _ _⟩
  xinj ha := (v_real ha).elim fun _ hr => (h.x hr).injective
  yinj ha := (v_real ha).elim fun _ hr => (h.y hr).injective
  xlat ha d e := by simpa using (h.x ha).lat hl d e
  ylat ha d e := by simpa using (h.y ha).lat hl d e

omit hl

/-! Rigidity for asymptotic maps. -/

variable {D : ι → Cell p}

structure Spreads (l : Filter ι) (r : ℝ) (k : ℕ) (f : ∀ i, (C i).M →+ (D i).M) : Prop where
  pos : 0 < r
  depth {a c} (hc : c < r*a) : ∀ᶠ i in l,
    (∀ x ∈ (C i).xt a, f i x ∈ (D i).xt c) ∧
    (∀ x ∈ (C i).yt a, f i x ∈ (D i).yt c)
  move {a b c d} (hc : c < r*a) (hd : d < r*b)
    (z : Chart p) (j : WeilGroup p) (hj : j.deg = 0)
    {m n : ℕ} (hm : (p:ℕ)^k ∣ m) (hn : (p:ℕ)^k ∣ n) (lt : n < r*m) :
    ∀ᶠ i in l, ∀ x ∈ (C i).L a b, f i (step z j ^ m • x) ∈ step z j ^ n • (D i).L c d

variable {r : ℝ} {k : ℕ} {f : ∀ i, (C i).M →+ (D i).M}

private theorem Spreads.exists_map (h : Spreads l r k f) :
    ∃ g : (horizon l C).M →+ (horizon l D).M, ∀ x,
      g (limit l C x) = limit l D (fun i => f i (x i)) := by
  let e := (limit l C).toAddMonoidHom.liftOfSurjective (G₃ := (horizon l D).M) (limit_surj l C)
  let t := (limit l D).toAddMonoidHom.comp (AddMonoidHom.piMap f)
  have ht : (limit l C).toAddMonoidHom.ker ≤ t.ker := by
    intro x hx
    change limit l D (fun i => f i (x i)) = 0
    apply limit_zero.mpr
    intro c
    obtain ⟨a,ha⟩ := exists_gt (c/r)
    filter_upwards [h.depth ((div_lt_iff₀' h.pos).mp ha),
      limit_zero.mp (show limit l C x = 0 from hx) a] with i hi he
    obtain ⟨s,hs,t,ht,eq⟩ := Submodule.mem_sup.mp he
    rw [← eq,map_add]
    exact Submodule.add_mem_sup (hi.1 _ hs) (hi.2 _ ht)
  exact ⟨e ⟨t,ht⟩, fun x => DFunLike.congr_fun
    (congrArg Subtype.val (e.symm_apply_apply ⟨t,ht⟩)) x⟩

private theorem mid {c} (hr : 0 < r) (h : c < r*a) : ∃ d < a, c < r*d := by
  obtain ⟨d,cd,da⟩ := exists_between ((div_lt_iff₀' hr).mpr h)
  exact ⟨d,da,(div_lt_iff₀' hr).mp cd⟩

/-- Package the two conclusions by comparing scalars (compare 1 and 0 to get vanishing). -/
def Compares (r : ℝ) (s t : AInf p) : Prop :=
  ∀ k : ℤ, r = (p:ℝ)^k → t = (AInf.phi ^ k) s

include hl

theorem Spreads.horizon_map (h : Spreads l r k f) :
    ∃ g : (horizon l C).M →+ (horizon l D).M,
      (∀ x, g (limit l C x) = limit l D (fun i => f i (x i))) ∧ Flows r k g := by
  obtain ⟨g,hg⟩ := h.exists_map
  refine ⟨g, hg, h.pos, ?_, ?_⟩
  · intro x a b hx
    obtain ⟨y,hy,rfl⟩ := representative hl hx
    rw [hg]
    apply HasDepth.mem
    intro c hc d hd
    obtain ⟨u,ua,cu⟩ := mid h.pos hc
    obtain ⟨w,wb,dw⟩ := mid h.pos hd
    filter_upwards [hy u ua w wb,h.depth cu,h.depth dw] with i hi h1 h2
    exact ⟨h1.1 _ hi.1, h2.2 _ hi.2⟩
  · intro x a b hx z j hj m n hm hn lt
    obtain ⟨y,hy,rfl⟩ := representative hl hx
    rw [← map_smul,hg]
    apply in_image_of hl
    intro c hc d hd e
    obtain ⟨u,ua,cu⟩ := mid h.pos hc
    obtain ⟨w,wb,dw⟩ := mid h.pos hd
    filter_upwards [hy u ua w wb,h.move cu dw z j hj hm hn lt] with i hi he
    exact Submodule.mem_sup_left (he _ hi)

omit hl in
private theorem uniform {P : (i : ι) → (C i).M → Prop}
    (h : ∀ x, HasDepth l x a b → ∀ᶠ i in l, P i (x i)) :
    ∀ᶠ i in l, ∀ x ∈ (C i).L a b, P i x := by
  choose x hx ht using show ∀ i, ∃ x ∈ (C i).L a b, P i x → ∀ y ∈ (C i).L a b, P i y from by
    intro i
    by_cases p : ∀ y ∈ (C i).L a b, P i y
    · exact ⟨0,Submodule.zero_mem _,fun _ => p⟩
    · push Not at p
      obtain ⟨x,hx,hn⟩ := p
      exact ⟨x,hx,fun h => (hn h).elim⟩
  exact (h x (fun _ hc _ hd => Eventually.of_forall fun i =>
    (C i).Lanti hc.le hd.le (hx i))).mono ht

theorem Spreads.rigid (h : Spreads l r k f) (source : Stable l C) (target : Stable l D)
    (n : ℕ) (kill : ∀ i (x : (D i).M), (p:ℕ)^n • x = 0)
    {s t : AInf p} (hst : Compares r s t) (a b e : ℝ) :
    ∀ᶠ i in l, ∀ x ∈ (C i).L a b,
      f i (xi s • x) - xi t • f i x ∈ (D i).E e := by
  obtain ⟨g,hg,flow⟩ := h.horizon_map hl
  have rig : Rigid r g := by
    apply flow.rigid (source.complete hl) (target.complete hl) n
    intro x _ _ _
    obtain ⟨y,hy⟩ := limit_surj l D (g x)
    rw [← hy, ← map_smul]
    have : (p : Ax p)^n • y = 0 := by
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      exact funext fun i => kill _ _
    rw [this, map_zero]
  apply uniform
  intro x hx
  have eq : g (xi s • limit l C x) = xi t • g (limit l C x) := by
    by_cases h : ∀ k : ℤ, r ≠ (p:ℝ)^k
    · rw [rig.off h (Submodule.smul_mem _ _ hx.mem), rig.off h hx.mem,smul_zero]
    push Not at h
    obtain ⟨k,hk⟩ := h
    rw [hst k hk]
    exact rig.aligned hk s hx.mem
  rw [← map_smul,hg,hg,← map_smul,← sub_eq_zero,← map_sub] at eq
  exact limit_zero.mp eq e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.L
