module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Chamber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Aim

/-!
# Positive homotopy algebra: scope discipline and congruence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

/-- Chamber at one placement. -/
abbrev Local (W : C) := Chamber W (fun _ : Unit => 0)

variable {D : Local W} {s t : Scope}

section
variable {X Y Z U : Port}

/-- Support condition. -/
def Keeps (D : Local W) (s : Scope) (f : Cargo W X Y) : Prop :=
  f.fin.Supported (D.rel s ())

namespace Keeps
variable {f g : Cargo W X Y}

lemma fin (h : Keeps D s f) : f.fin.Supported (D.rel s ()) := h

lemma actual (h : Keeps D s f) : f.actual.Supported (D.rel s ()) :=
  f.supported_actual (D.rel_closed _ _) h

lemma of_actual (h : f.actual.Supported (D.rel s ())) : Keeps D s f :=
  f.supported_fin h

lemma mono (h : Keeps D s f) (e : s ⊆ t) : Keeps D t f :=
  h.fin.mono (D.rel_mono e _)

lemma zero : Keeps D s (0 : Cargo W X Y) :=
  QMat.Supported.zero

lemma add (hf : Keeps D s f) (hg : Keeps D s g) : Keeps D s (f+g) :=
  hf.fin.add hg.fin

lemma sub (hf : Keeps D s f) (hg : Keeps D s g) : Keeps D s (f-g) :=
  hf.fin.sub hg.fin

lemma mul {g : Cargo W Y Z} (hg : Keeps D s g) (hf : Keeps D s f) : Keeps D s (g*f) :=
  hg.fin.mul hf.fin

lemma rev {g : Cargo W Y Z} (hg : Keeps D s g) (hf : Keeps D s f) : Keeps D s (g.rev f) :=
  hg.fin.rev hf.fin

lemma comm {g : Cargo W Z U} (hf : Keeps D s f) (hg : Keeps D t g) (h : Disjoint s t) :
    f.actual.Comm g.actual :=
  hf.actual.comm hg.actual (fun _ hx _ hy => D.comm h (D.rel_le _ _ hx) (D.rel_le _ _ hy))

end Keeps

/-- Dormant projector, diagonal. -/
def screen (D : Local W) (s : Scope) (X : Port) : Cargo W X X :=
  Cargo.diag X _ (D.tame s ())

lemma screen_actual : (screen D s X).actual = RM.diag X.list _ (D.tame s ()) := rfl

lemma keeps_screen : Keeps D s (screen D s X) :=
  Cargo.supported_diag X _ (D.rel_idem s ())

lemma screen_mul : screen D s X * screen D t X = screen D (s∪t) X :=
  (Cargo.diag_mul_diag X _ _ (D.tame ..) (D.tame ..)).trans
    (Cargo.diag_congr X (D.union ..).symm)

lemma screen_absorb (h : s ⊆ t) : screen D t X * screen D s X = screen D t X := by
  rw [screen_mul, Finset.union_eq_left.mpr h]

@[simp] lemma screen_target : screen D VX X = 1 :=
  Cargo.diag_eq_one X (D.target _)

lemma Keeps.screen_comm {f : Cargo W X Y} (hf : Keeps D s f) :
    screen D t Y * f = f * screen D t X :=
  f.diag_comm _ _ (fun i j n => Chamber.commute_rel (hf.actual.coeff_mem i j n) _)

end

abbrev lowSlope := ramp 0
abbrev midSlope := ramp 1
abbrev highSlope := ramp 2

lemma low_mid (n) : lowSlope n < midSlope n := ramp_sep (by norm_num) _ _
lemma mid_high (n) : midSlope n < highSlope n := ramp_sep (by norm_num) _ _

def PosLabel.slope : PosLabel → ℤ → Slope
  | .x => lowSlope
  | .made (.c _) => lowSlope
  | .made (.b _) => highSlope

lemma PosLabel.rise (w : PosLabel) : StrictMono w.slope := by
  cases w with
  | x => exact ramp_strictMono _
  | made i => cases i <;> exact ramp_strictMono _

structure Spire (D : Local W) (w : PosLabel) where
  l : ℤ → RList
  d (n) : Cargo W ⟨l n, w.slope n⟩ ⟨l (n+1), w.slope (n+1)⟩
  sq (n) : d (n+1) * d n = 0
  local_d (n) : Keeps D (home w) (d n)
  shining_d (n) : (d n).actual.Shining
  bounded : RList.Bounded l

variable {w y z u : PosLabel}
variable {X : Spire D w} {Y : Spire D y} {Z : Spire D z} {U : Spire D u}

abbrev Spire.port (X : Spire D w) (n : ℤ) : Port :=
  ⟨X.l n, w.slope n⟩

/-- Family of coupled arrows. -/
def Beam (X : Spire D w) (Y : Spire D y) :=
  ∀ n, Cargo W (X.port n) (Y.port n)

namespace Beam

instance : AddCommGroup (Beam X Y) :=
  inferInstanceAs (AddCommGroup (∀ n, Cargo W (X.port n) (Y.port n)))

instance : HMul (Beam Y Z) (Beam X Y) (Beam X Z) :=
  ⟨fun f g n => f n * g n⟩

@[ext] lemma ext {f g : Beam X Y} (h : ∀ n, f n = g n) : f = g := funext h

@[simp] lemma zero_apply (n) : (0 : Beam X Y) n = 0 := rfl
@[simp] lemma add_apply (f g : Beam X Y) (n) : (f+g) n = f n + g n := rfl
@[simp] lemma sub_apply (f g : Beam X Y) (n) : (f-g) n = f n - g n := rfl
@[simp] lemma mul_apply (f : Beam Y Z) (g : Beam X Y) (n) : (f*g) n = f n * g n := rfl

protected lemma mul_assoc (f : Beam Z U) (g : Beam Y Z) (h : Beam X Y) :
    f*g*h = f*(g*h) :=
  ext fun _ => Cargo.mul_assoc ..

@[simp] protected lemma zero_mul (f : Beam X Y) : (0 : Beam Y Z) * f = 0 :=
  ext fun _ => Cargo.zero_mul ..

@[simp] protected lemma mul_zero (f : Beam Y Z) : f * (0 : Beam X Y) = 0 :=
  ext fun _ => Cargo.mul_zero ..

protected lemma mul_add (f : Beam Y Z) (g h : Beam X Y) :
    f*(g+h) = f*g + f*h :=
  ext fun _ => Cargo.mul_add ..

protected lemma add_mul (f g : Beam Y Z) (h : Beam X Y) :
    (f+g)*h = f*h + g*h :=
  ext fun _ => Cargo.add_mul ..

protected lemma mul_sub (f : Beam Y Z) (g h : Beam X Y) :
    f*(g-h) = f*g - f*h :=
  ext fun _ => Cargo.mul_sub ..

protected lemma sub_mul (f g : Beam Y Z) (h : Beam X Y) :
    (f-g)*h = f*h - g*h :=
  ext fun _ => Cargo.sub_mul ..

end Beam

namespace Spire
variable (X)

/-- Dormant projector for a Spire in given scope. -/
def mask (s : Scope) : Beam X X :=
  fun _ => screen D s _

lemma mask_d (s : Scope) (n) :
    X.mask s (n+1) * X.d n = X.d n * X.mask s n :=
  (X.local_d n).screen_comm

lemma mask_support (s : Scope) (n) :
    Keeps D s (X.mask s n) :=
  keeps_screen

lemma mask_absorb (h : s ⊆ t) : X.mask t * X.mask s = X.mask t :=
  Beam.ext fun _ => screen_absorb h

lemma mask_idem (s : Scope) : X.mask s * X.mask s = X.mask s :=
  X.mask_absorb (by rfl)

end Spire

/-- Framed chain map through degree k. -/
structure Works (k : ℤ) (s : Scope) (f : Beam X Y) : Prop where
  src : home w ⊆ s
  dst : home y ⊆ s
  support (n) : Keeps D s (f n)
  chain (n) : n ≤ k → Y.d n * f n = f (n+1) * X.d n

variable {k l : ℤ} {f g : Beam X Y}

namespace Works

lemma frame (hf : Works k s f) : Y.mask s * f = f * X.mask s :=
  Beam.ext fun n => (hf.support n).screen_comm

lemma grow (hf : Works k s f) (h : s ⊆ t) : Works k t f where
  src := hf.src.trans h
  dst := hf.dst.trans h
  support n := (hf.support n).mono h
  chain := hf.chain

lemma down (hf : Works k s f) (h : l ≤ k) : Works l s f :=
  { hf with chain := fun n hn => hf.chain n (hn.trans h) }

lemma mul {g : Beam Y Z} (hg : Works k s g) (hf : Works k s f) :
    Works k s (g*f) where
  src := hf.src
  dst := hg.dst
  support n := (hg.support n).mul (hf.support n)
  chain n hn := by
    rw [Beam.mul_apply,Beam.mul_apply,← Cargo.mul_assoc,hg.chain n hn,
      Cargo.mul_assoc,hf.chain n hn,← Cargo.mul_assoc]

lemma add (hf : Works k s f) (hg : Works k s g) : Works k s (f+g) where
  src := hf.src
  dst := hf.dst
  support n := (hf.support n).add (hg.support n)
  chain n hn := by
    rw [Beam.add_apply,Beam.add_apply,Cargo.mul_add,Cargo.add_mul,hf.chain n hn,hg.chain n hn]

lemma sub (hf : Works k s f) (hg : Works k s g) : Works k s (f-g) where
  src := hf.src
  dst := hf.dst
  support n := (hf.support n).sub (hg.support n)
  chain n hn := by
    rw [Beam.sub_apply,Beam.sub_apply,Cargo.mul_sub,Cargo.sub_mul,hf.chain n hn,hg.chain n hn]

lemma mask (h : home w ⊆ s) : Works k s (X.mask s) :=
  ⟨h,h,X.mask_support _,fun n _ => (X.mask_d s n).symm⟩

end Works

section

/-- Boundary with finite-depth witnesses. In solid mode the witnesses
are required to lift with the strong bound. In both modes with
support and positive delay. -/
def Bounds (solid : Prop) (k : ℤ) (s : Scope) (f : Beam X Y) : Prop :=
  ∃ h : ∀ n, CQ W (X.l (n+1)) (Y.l n),
    (∀ n, Mellow (D.rel s ()) (h n)) ∧
    (solid → ∀ n, Realized (X.port (n+1)) (Y.port n) (h n)) ∧
    ∀ n, n+1 ≤ k →
      (f (n+1)).fin = (Y.d n).fin * h n + h (n+1) * (X.d (n+1)).fin

variable {b c : Prop}

namespace Bounds

lemma down (hf : Bounds b k s f) (h : l ≤ k) : Bounds b l s f := by
  obtain ⟨_,e,r,d⟩ := hf
  exact ⟨_,e,r,fun n hn => d n (hn.trans h)⟩

lemma grow (hf : Bounds b k s f) (h : s ⊆ t) : Bounds b k t f := by
  obtain ⟨_,e,r,d⟩ := hf
  exact ⟨_,fun n => (e n).mono (D.rel_mono h _),r,d⟩

lemma weak (hf : Bounds b k s f) (h : c → b) : Bounds c k s f := by
  obtain ⟨_,e,r,d⟩ := hf
  exact ⟨_,e,fun hc => r (h hc),d⟩

lemma zero : Bounds b k s (0 : Beam X Y) :=
  ⟨fun _ => 0, fun _ => .zero, fun _ _ => .zero, by simp⟩

lemma add (hf : Bounds b k s f) (hg : Bounds b k s g) : Bounds b k s (f+g) := by
  obtain ⟨u,e,r,d⟩ := hf
  obtain ⟨v,e',r',d'⟩ := hg
  refine ⟨fun n => u n + v n, fun n => (e n).add (e' n),
    fun hb n => (r hb n).add (r' hb n), fun n hn => ?_⟩
  rw [Beam.add_apply,Cargo.add_fin,d n hn,d' n hn,QMat.mul_add,QMat.add_mul]
  abel

lemma neg (hf : Bounds b k s f) : Bounds b k s (-f) := by
  obtain ⟨u,e,r,d⟩ := hf
  refine ⟨fun n => -u n, fun n => (e n).neg, fun hb n => (r hb n).neg,
    fun n hn => ?_⟩
  change -(f (n+1)).fin = _
  rw [d n hn,QMat.mul_neg,QMat.neg_mul,neg_add]

lemma post (hf : Bounds b k s f) (g : Beam Y Z)
    (hg : ∀ n, Keeps D s (g n))
    (hc : ∀ n, n ≤ k → Z.d n * g n = g (n+1) * Y.d n) :
    Bounds b k s (g*f) := by
  obtain ⟨u,e,r,d⟩ := hf
  refine ⟨fun n => (g n).fin * u n, fun n => (e n).mul_left (hg n).fin,
    fun hb n => (r hb n).mul_left (g n), fun n hn => ?_⟩
  rw [Beam.mul_apply,Cargo.mul_fin,d n hn,QMat.mul_add]
  simp only [← QMat.mul_assoc]
  rw [← Cargo.mul_fin, ← hc n (by omega), Cargo.mul_fin]

lemma mul_right (hf : Bounds b k s f) {g : Beam Z X} (hg : Works k s g) :
    Bounds b k s (f*g) := by
  obtain ⟨u,e,r,d⟩ := hf
  refine ⟨fun n => u n * (g (n+1)).fin, fun n => (e n).mul_right (hg.support _).fin,
    fun hb n => (r hb n).mul_right (g (n+1)), fun n hn => ?_⟩
  rw [Beam.mul_apply,Cargo.mul_fin,d n hn,QMat.add_mul]
  simp only [QMat.mul_assoc]
  rw [← Cargo.mul_fin, hg.chain _ hn, Cargo.mul_fin]

lemma of_cargo
    (h : ∀ n, Cargo W (X.port (n+1)) (Y.port n)) (he : ∀ n, Keeps D s (h n))
    (hd : ∀ n, (h n).Strong)
    (eq : ∀ n, n+1 ≤ k → f (n+1) = Y.d n * h n + h (n+1) * X.d (n+1)) :
    Bounds True k s f :=
  ⟨_,fun n => (hd n).mellow (D.rel_closed ..) (he n).fin, fun _ n => (hd n).realized,
    fun n hn => congrArg Cargo.fin (eq n hn)⟩

lemma via_cargo (hf : Bounds True k s f) :
    ∃ h : ∀ n, Cargo W (X.port (n+1)) (Y.port n),
      (∀ n, Keeps D s (h n)) ∧ (∀ n, (h n).Strong) ∧
      ∀ n, n+1 ≤ k → f (n+1) = Y.d n * h n + h (n+1) * X.d (n+1) := by
  obtain ⟨u,e,r,d⟩ := hf
  choose a ha aa using r trivial
  refine ⟨a, ?_, aa, fun n hn => Cargo.fin_injective ?_⟩
  · intro n; rw [Keeps,ha]; exact (e n).supp
  · rw [d _ hn,Cargo.add_fin,Cargo.mul_fin,Cargo.mul_fin,ha,ha]

end Bounds

/-- Homotopy relation after dormant postprojection. -/
def Agree (solid : Prop) (k : ℤ) (s : Scope) (f g : Beam X Y) : Prop :=
  Bounds solid k s (Y.mask s * (f-g))

namespace Agree

lemma bounds (h : Agree b k s f g) : Bounds b k s (Y.mask s * (f-g)) := h

lemma down (h : Agree b k s f g) (e : l ≤ k) : Agree b l s f g :=
  h.bounds.down e

lemma weaken (h : Agree True k s f g) : Agree b k s f g :=
  h.bounds.weak (fun _ => trivial)

lemma grow (h : Agree b k s f g) (e : s ⊆ t) : Agree b k t f g := by
  have hf := (h.bounds.grow e).post (Y.mask t) (Y.mask_support t)
    (fun n _ => (Y.mask_d t n).symm)
  rwa [← Beam.mul_assoc,Y.mask_absorb e] at hf

@[refl] lemma refl (f : Beam X Y) : Agree b k s f f := by
  rw [Agree, sub_self, Beam.mul_zero]
  exact Bounds.zero

@[symm] lemma symm (h : Agree b k s f g) : Agree b k s g f := by
  rw [Agree,Beam.mul_sub, ← neg_sub, ← Beam.mul_sub]
  exact h.bounds.neg

lemma trans {j : Beam X Y} (h : Agree b k s f g) (h' : Agree b k s g j) :
    Agree b k s f j := by
  rw [Agree, show f-j = (f-g)+(g-j) by abel, Beam.mul_add]
  exact h.bounds.add h'.bounds

instance : Trans (Agree (X := X) (Y := Y) b k s) (Agree b k s) (Agree b k s) :=
  ⟨trans⟩

lemma sub_zero_iff : Agree b k s (f-g) 0 ↔ Agree b k s f g := by
  rw [Agree,sub_zero,Agree]

lemma of_eq (e : f = g) : Agree b k s f g := e ▸ refl f

lemma of_sub_eq {f' g' : Beam X Y} (h : Agree b k s f g) (e : f-g = f'-g') :
    Agree b k s f' g' := by
  rw [Agree, ← e]
  exact h.bounds

lemma add {f' g' : Beam X Y} (h : Agree b k s f g) (h' : Agree b k s f' g') :
    Agree b k s (f+f') (g+g') := by
  rw [Agree, show f+f'-(g+g') = (f-g)+(f'-g') by abel, Beam.mul_add]
  exact h.bounds.add h'.bounds

lemma sub {f' g' : Beam X Y} (h : Agree b k s f g) (h' : Agree b k s f' g') :
    Agree b k s (f-f') (g-g') :=
  (h.add h'.symm).of_sub_eq (by abel)

lemma left (h : Agree b k s f g) {i : Beam Y Z} (hi : Works k s i) :
    Agree b k s (i*f) (i*g) := by
  rw [Agree, ← Beam.mul_sub, ← Beam.mul_assoc, hi.frame, Beam.mul_assoc]
  exact h.bounds.post i hi.support hi.chain

lemma right (h : Agree b k s f g) {i : Beam Z X} (hi : Works k s i) :
    Agree b k s (f*i) (g*i) := by
  rw [Agree, ← Beam.sub_mul, ← Beam.mul_assoc]
  exact h.bounds.mul_right hi

lemma zero_iff : Agree b k s f 0 ↔ Bounds b k s (Y.mask s * f) := by
  rw [Agree,sub_zero]

end Agree

end

/-! Milnor-limit ghost product. -/

/-- Homotopy of the actual raw matrices (before tilt), with positive
delay and forward bound. No condition that after tilt the homotopy
would be regular! -/
def RawBoundary (k : ℤ) (s : Scope) (f : Beam X Y) : Prop :=
  ∃ h : ∀ n, RMat W (X.l (n+1)) (Y.l n),
    (∀ n, RawSupported (D.rel s ()) (h n)) ∧
    (∀ n, ∃ ε > 0, (h n).Decay ε (RMat.gap _ _ 1)) ∧
    ∀ n, n+1 ≤ k →
      (f (n+1)).raw = (Y.d n).raw * h n + h (n+1) * (X.d (n+1)).raw

private lemma decode_boundary (u : ∀ n, CQ W (X.l (n+1)) (Y.l n))
    (e : ∀ n, Mellow (D.rel s ()) (u n))
    (cmp : ∀ n, n ≤ k → Compatible (u n))
    (d : ∀ n, n+1 ≤ k →
      (f (n+1)).fin = (Y.d n).fin * u n + u (n+1) * (X.d (n+1)).fin) :
    RawBoundary k s f := by
  have dec (n) : ∃ h : RMat W (X.l (n+1)) (Y.l n), RawSupported (D.rel s ()) h ∧
      (∃ ε > 0, h.Decay ε (RMat.gap _ _ 1)) ∧ (n ≤ k → CutOf (u n) h) := by
    by_cases hi : n ≤ k
    · obtain ⟨a,ha,_,wa⟩ := e n
      obtain ⟨h,hh,wh⟩ := (cmp n hi).fullness ⟨a,ha,wa⟩
      exact ⟨h, hh.rawSupported (D.rel_closed _ _) (e n).supp, wh, fun _ => hh⟩
    · exact ⟨0, fun _ _ => (Formal.support _).zero_mem, ⟨1,zero_lt_one,.zero⟩,
        fun hf => (hi hf).elim⟩
  choose h hs hw hh using dec
  refine ⟨h,hs,hw,fun n hn => (Cargo.cut _).faithful ?_⟩
  rw [d n hn]
  exact (.add (.mul (Cargo.cut _) (hh n (by omega))) (.mul (hh _ hn) (Cargo.cut _)))

lemma RawBoundary.post (hf : RawBoundary k s f)
    {p : Beam Y Z} (wp : Works k s p) (strong : ∀ n, (p n).Strong) :
    Bounds True k s (p*f) := by
  obtain ⟨u,us,uw,du⟩ := hf
  have fw n : ForwardBound (u n) :=
    let ⟨_,h,w⟩ := uw n
    w.relax h.le
  choose v hv using fun n => (fw n).exists_cut
  refine ⟨fun n => (p n).fin * v n, fun n =>
    ((strong n).mellow (D.rel_closed ..) (wp.support n)).mul_right
      ((hv n).supported (us n)), fun _ n => ?_, fun n hn => ?_⟩
  · -- Delayed homotopy by postcomposing the forward one.
    have dec : ((p n).raw * u n).Decay 10 (RMat.gap _ _ 100) :=
      (gap_mul (strong n) (fw n) (by decide) le_rfl le_rfl).relax (by norm_num)
    refine ⟨Cargo.ofStrong _ _ _ dec, ?_, Cargo.strong_ofStrong ..⟩
    refine (Cargo.cut _).unique ?_
    rw [Cargo.ofStrong_raw]
    exact .mul (Cargo.cut _) (hv n)
  · have d : (f (n+1)).fin = (Y.d n).fin * v n + v (n+1) * (X.d (n+1)).fin := by
      refine (Cargo.cut _).unique ?_
      rw [du n hn]
      exact .add (.mul (Cargo.cut _) (hv _)) (.mul (hv _) (Cargo.cut _))
    rw [Beam.mul_apply,Cargo.mul_fin,d,QMat.mul_add,← QMat.mul_assoc,← Cargo.mul_fin,
      ← wp.chain n (by omega),Cargo.mul_fin]
    simp only [QMat.mul_assoc]

private lemma exists_shift (A : ℤ → Type*) (v : ∀ n, A (n+1)) :
    ∃ h : ∀ n, A n, ∀ n, h (n+1) = v n :=
  ⟨_,Equiv.piCongrLeft_apply_apply A (Equiv.addRight 1) v⟩

private lemma pred_exists (i : ℤ) : ∃ n : ℤ, i = n+1 :=
  ⟨i-1,by omega⟩

lemma diff_add {X Y : RList} (f g : CQ W X Y) :
    diff (f+g) = diff f + diff g := by
  rw [diff,diff,diff,QMat.pull_add,QMat.mul_add,QMat.add_mul]
  abel

lemma Bounds.square {g : Beam Y Z}
    (hf : Bounds False k s f) (hg : Bounds False k s g)
    (wf : Works k s f) (wg : Works k s g) :
    RawBoundary (k-1) s (g*f) := by
  obtain ⟨u,us,_,du⟩ := hf
  obtain ⟨v,vs,_,dv⟩ := hg
  -- The compatibility defect of u anticommutes with d.
  have cycle (n) (hn : n+1 ≤ k) :
      diff (u (n+1)) * (X.d (n+1)).fin.pull point_next =
        -((Y.d n).fin * diff (u n)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm _ ((Y.d n).fin * diff (u n)),
      ← (Y.d n).compatible.mul_left_diff,
      ← (X.d (n+1)).compatible.mul_right_diff, ← diff_add, ← du n hn]
    exact (compatible_iff _).mp (f _).compatible
  -- Discrete-integrate v (defect u).
  choose y ys δ using fun n =>
    integration ((vs n).mul_right (us (n+1)).supp.diff)
  -- Correct g u by a boundary formed from y.
  obtain ⟨h,eh⟩ := exists_shift (fun n => CQ W (X.l (n+1)) (Z.l n))
    (fun n => (g (n+1)).fin * u (n+1) -
      ((Z.d n).fin * y n - y (n+1) * (X.d (n+1+1)).fin))
  refine decode_boundary h ?_ ?_ ?_
  · intro i
    obtain ⟨n,rfl⟩ := pred_exists i
    rw [eh]
    exact ((us _).mul_left (wg.support _).fin).sub
      (((ys n).mul_left ((Z.local_d _).mono wg.dst).fin).sub
        ((ys _).mul_right ((X.local_d _).mono wf.src).fin))
  · intro i hi
    obtain ⟨n,rfl⟩ := pred_exists i
    rw [compatible_iff,eh,diff_sub,diff_sub,(g _).compatible.mul_left_diff,
      (Z.d n).compatible.mul_left_diff,(X.d _).compatible.mul_right_diff,
      δ,δ,dv n (by omega), QMat.mul_assoc (v (n+1)) (diff _) _,
      cycle _ (by omega), QMat.mul_neg, QMat.add_mul]
    simp only [QMat.mul_assoc]
    abel
  · intro i hi
    obtain ⟨n,rfl⟩ := pred_exists i
    have sq : (Z.d (n+1)).fin * (Z.d n).fin = 0 :=
      congrArg Cargo.fin (Z.sq n)
    have sq' m : (X.d (m+1)).fin * (X.d m).fin = 0 :=
      congrArg Cargo.fin (X.sq m)
    rw [Beam.mul_apply,Cargo.mul_fin,du _ (by omega),QMat.mul_add,
      ← QMat.mul_assoc, ← Cargo.mul_fin, ← wg.chain _ (by omega),Cargo.mul_fin,
      eh,eh,QMat.mul_sub,QMat.mul_sub,QMat.sub_mul,QMat.sub_mul,
      ← QMat.mul_assoc _ _ (y n),sq,QMat.zero_mul]
    simp only [QMat.mul_assoc,sq',QMat.mul_zero]
    abel

lemma Agree.square {g : Beam Y Z}
    (hf : Agree False k s f 0) (hg : Agree False k s g 0)
    (wf : Works k s f) (wg : Works k s g)
    {p : Beam Z Z} (wp : Works k s p) (strong : ∀ n, (p n).Strong)
    (pg : Agree True k s (p*g) g) :
    Agree True (k-1) s (g*f) 0 := by
  refine ((pg.right wf).symm.down (by omega)).trans ?_
  rw [zero_iff] at hf hg ⊢
  have raw := hf.square hg ((Works.mask wf.dst).mul wf) ((Works.mask wg.dst).mul wg)
  rw [← Beam.mul_assoc _ (Y.mask s) f, Beam.mul_assoc (Z.mask s) g (Y.mask s),
    ← wg.frame, ← Beam.mul_assoc (Z.mask s) (Z.mask s), Z.mask_idem] at raw
  rw [← Beam.mul_assoc, ← Beam.mul_assoc, wp.frame, Beam.mul_assoc p _ g,
    Beam.mul_assoc]
  exact raw.post (wp.down (by omega)) strong

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
