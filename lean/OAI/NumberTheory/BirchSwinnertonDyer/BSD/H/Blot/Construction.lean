module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Blot.Drop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.ProbeImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.OutputMask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

/-!
# Blotting Witt vectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.Blot

open BN BN.World

open Font

structure Scene (p : Nat.Primes) (D : Type) where
  F : Form
  x : D → Ink p
  k : ℕ
  h : ℕ
  precise (q) : wPrecise p h k (F.f q)

namespace Scene

variable {p : Nat.Primes} {D : Type} (s : Scene p D) (R : Spin) (P : Page)

def wt (i : ℕ) : ℝ := (p:ℝ)^i * wScale p s.h

lemma pos (i) : 0 < s.wt i := by
  have : 0 < (p:ℝ) := by exact_mod_cast p.property.pos
  exact mul_pos (pow_pos this _) (wScale_pos ..)

lemma sharp (q) : wPrecise p s.h s.k (s.F.target R q) := s.precise _

def spot : Gaze (CPlus p) D :=
  fun A m => ∀ᵐ q ∂Lam, A.GDepth P q s.k (s.F.target R q) (m.font s.x)

def dry : Gaze (CPlus p) D :=
  fun A m => ∀ (U : Cell) (q : Plane) (_ : q ∈ U) b (_ : ∀ r ∈ U, b ≤ s.F.target R r),
    Depth s.k b (A.fontProj P U (m.font s.x))

lemma persistent : (s.spot R P).Persistent := by
  intro _ _ _ _ h ok
  filter_upwards [ok] with q oq using h.gDepth oq

lemma closed : ClosedTest (fun m => s.dry R P _ m) := by
  unfold dry
  iterate 5 (apply ClosedTest.all; intro)
  apply ClosedTest.depth

lemma local_lower {q b} (lt : b < s.F.target R q) :
    ∀ᶠ U in cells q, ∀ r ∈ U, b ≤ s.F.target R r := by
  obtain ⟨U,h,k⟩ := Cell.exists_mem_subset
    (((s.F.isProfile R).continuous.tendsto q) (le_mem_nhds lt))
  filter_upwards [cells_le h] with _ le _ hr using k (le hr)

lemma dry_le : s.dry R P ≤ s.spot R P := by
  intro A m good
  refine .of_forall fun q b lt => ?_
  obtain ⟨U,h,k⟩ := cells_exists (s.local_lower R lt)
  exact ⟨_,h,good U q h b k⟩

variable {A : BandAlg (CPlus p)} {n : ℕ}

/-- Projected weighted depth bounds on cells. -/
def Color (x : WittVector p A) : Prop :=
  ∀ U : Cell, ∀ b, (∀ q ∈ U, b ≤ s.F.target R q) →
    WDepth s.k (wScale p s.h) b (A.wProj P (U.dilate (wScale p s.h)) x)

lemma sum_color {I : Type} [Fintype I] {x : I → WittVector p A}
    (h : ∀ i, s.Color R P (x i)) : s.Color R P (∑ i, x i) := by
  intro U b le
  rw [map_sum]
  exact WDepth.sum fun i _ => h i U b le

def residual (m : Listener D A) (x : WittVector p A) : WittVector p A :=
  liftW s.h (m.font s.x) - x

variable {m : Listener D A} {x : WittVector p A}

lemma finish (h : s.Color R P x) (quiet : WQuiet s.k (s.residual m x)) : s.dry R P _ m := by
  intro U q hq b le
  refine (A.wDepth_proj P U _ ((s.sharp R q).mono le_rfl (le q hq))).mp ?_
  have t := quiet.proj P (U.dilate (wScale p s.h))
  rw [residual,map_sub,wQuiet_sub] at t
  intro i hi
  rw [t i hi]
  exact h U b le i hi

lemma deficit (less : n < s.k) (h : s.Color R P x)
    (quiet : WQuiet n (s.residual m x)) (ok : s.spot R P _ m) :
    ∀ᵐ q ∂Lam, A.DeepAt P q (s.F.stretch R (s.wt n) q) ((s.residual m x).coeff n) := by
  have tend : Tendsto (fun q : Plane => (s.wt n)⁻¹ • q) (ae Lam) (ae Lam) := by
    refine (Lam_dilate (inv_pos.mpr (s.pos n))).quasiMeasurePreserving.tendsto_ae.mono_right ?_
    intro t ht
    rw [mem_ae_iff] at ht ⊢
    simp [ht]
  filter_upwards [tend.eventually ok] with q hq b lt
  have lt' := (div_lt_iff₀' (s.pos n)).mpr lt
  obtain ⟨U,mq,low,d⟩ := cells_exists ((s.local_lower R lt').and (hq.cells lt'))
  have prec := (s.sharp R _).mono le_rfl lt'.le
  have dep : WDepth s.k (wScale p s.h) (b / s.wt n)
      (A.wProj P (U.dilate (wScale p s.h)) (s.residual m x)) := by
    rw [residual,map_sub]
    exact ((A.wDepth_proj P U _ prec).mpr d).sub (h _ _ low)
  refine ⟨U.dilate (s.wt n), Cell.mem_dilate.mpr mq, ?_⟩
  rw [wt,Cell.dilate_mul,← quiet.coeff_proj]
  nth_rw 1 [← mul_div_cancel₀ b (s.pos n).ne']
  exact dep n less

variable {ι : Type} {z : Zoom ι} {v : View (CPlus p) z} {e : Venue v D} {w : World v}

private lemma lift_bound {c : ι → Base} (a : ℕ → Run v) (ha : ∀ i, BN.Bounded w c (a i)) :
    ∃ y : WittVector p (BN.bounded w c), ∀ i, (y.coeff i).val = a i :=
  ⟨WittVector.mk p fun i => ⟨_,ha i⟩, fun _ => rfl⟩

/-- One clause of a splitting, wetted at center and the displaced point.
Transport from there makes its weighted bounds track the affine profile. -/
lemma color_wet (T : Theater w) (j)
    (y : WittVector p (BN.bounded w e.c))
    (wet : ∀ i, Wet e w s.F R (s.wt i) j (y.coeff i).val) :
    s.Color R P (WittVector.map (T.eval _).toRingHom y) := by
  intro U b le
  have pos := wScale_pos p s.h
  rcases le_or_gt b 0 with nonpos|posb
  · refine WDepth.proj (WDepth.mono ?_ pos.le nonpos) _ _
    intro i hi
    rw [mul_zero,WittVector.map_coeff]
    exact T.deep (x := y.coeff i) (Cheap.val (wet i).center)
  let d := s.F.offset R j
  let c := e.side s.F R j
  let r := (s.F.a j).2
  have bound : ∀ q ∈ U, ⟪Base.plane (-d),q⟫ ≤ r-b := by
    intro q hq
    have h : b ≤ ⟪Base.plane d,q⟫ + r :=
      (le_max_iff.mp ((le q hq).trans (s.F.target_le R q j))).resolve_left (not_le.mpr posb)
    rw [map_neg,inner_neg_left]
    linarith only [h]
  obtain ⟨Y,eqY⟩ := lift_bound (c := c) _ (fun i => (wet i).side.bounded)
  have deep : WDepth s.k (wScale p s.h) r (WittVector.map (T.eval _).toRingHom Y) := by
    intro i hi
    rw [WittVector.map_coeff]
    exact T.deep (x := Y.coeff i) (by rw [eqY]; exact (wet i).side)
  obtain ⟨sh,t⟩ := T.transport (c := c) (c' := e.c) (d := -d)
    (.of_forall fun i => (add_neg_cancel_right (e.c i) d).symm)
  rw [show b = r - (r-b) by ring]
  refine sh.wDepth_proj ?_ pos bound deep
  intro i _ V a bd
  rw [ghost_map,ghost_map]
  apply t _ _ _ P V a bd
  have eq : WittVector.map (BN.bounded w c).val.toRingHom Y =
      WittVector.map (BN.bounded w e.c).val.toRingHom y := by
    apply WittVector.ext
    intro l
    rw [WittVector.map_coeff,WittVector.map_coeff]
    exact eqY _
  exact (ghost_map _ Y i).symm.trans
    ((congrArg (WittVector.ghostComponent i) eq).trans (ghost_map _ y i))

abbrev Stack (s : Scene p D) :=
  Option s.F.I → WittVector p (Wire (CPlus p) D)

def error (y : s.Stack) : WittVector p (Wire (CPlus p) D) :=
  WittVector.map baseWire (lifts s.h s.x) - ∑ j, y j

def Unspools (y : s.Stack) (e : Venue v D) (w : World v) : Prop :=
  ∀ j i, Wet e w s.F R (s.wt i) j ((e.plug R).play ((y j).coeff i))


lemma correction {J M L I : Type} [CommRing J] [CommRing M] [CommRing L]
    [Fintype I] (x : WittVector p J) (a : I → WittVector p J)
    (y : WittVector p M) (b : I → WittVector p M) (f : J →+* L) (g : M →+* L)
    (h : ∀ i, f (x.coeff i) = g (y.coeff i))
    (t : ∀ j i, f ((a j).coeff i) = g ((b j).coeff i)) (i) :
    f ((x - ∑ j, a j).coeff i) = g ((y - ∑ j, b j).coeff i) := by
  have h' : WittVector.map f x = WittVector.map g y :=
    WittVector.ext fun _ => by rw [WittVector.map_coeff,WittVector.map_coeff,h]
  have t' (j) : WittVector.map f (a j) = WittVector.map g (b j) :=
    WittVector.ext fun _ => by rw [WittVector.map_coeff,WittVector.map_coeff,t]
  rw [← WittVector.map_coeff,← WittVector.map_coeff]
  simp only [map_sub,map_sum,h',t']
private lemma total (y : s.Stack) (wet : s.Unspools R y e w)
    (T : Theater w) :
    ∃ x : WittVector p (T.band e.c), s.Color R P x ∧
      ∀ i, ∃ u : BN.bounded w e.c, u.val = (e.plug R).play ((s.error y).coeff i) ∧
        (s.residual (e.speaker T) x).coeff i = T.eval _ u := by
  choose a ha using fun j =>
    lift_bound _ (fun i => (Cheap.val (wet j i).center).bounded)
  let b := fun j => WittVector.map (T.eval e.c).toRingHom (a j)
  refine ⟨∑ j, b j,s.sum_color R P (fun j =>
    s.color_wet R P T j _ (fun i => by rw [ha]; exact wet j i)), ?_⟩
  let x := WittVector.map (e.emit w).toRingHom (lifts s.h s.x)
  intro i
  refine ⟨(x - ∑ j, a j).coeff i,?_,?_⟩
  · refine correction x a _ y (BN.bounded w e.c).val.toRingHom
      (e.plug R).play (fun i => ?_) ha _
    dsimp only [x]
    rw [WittVector.map_coeff,WittVector.map_coeff]
    exact ((e.plug R).play_C _).symm
  · rw [residual,Listener.liftW_font]
    refine (correction x a _ b (T.eval e.c).toRingHom (RingHom.id _)
      (fun i => ?_) (fun j i => ?_) _).symm
    · dsimp only [x]
      rw [WittVector.map_coeff,WittVector.map_coeff]
      rfl
    · dsimp only [b]
      rw [WittVector.map_coeff]
      rfl

lemma transfer {y : s.Stack} (quiet : WQuiet n (s.error y))
    (wet : s.Unspools R y e w) (T : Theater w) :
    (n = s.k → s.dry R P _ (e.speaker T)) ∧
    (n < s.k → e.Already (s.spot R P) → ∀ᵐ q ∂Lam,
      OpenAt w e.c P ((e.plug R).play ((s.error y).coeff n)) q
        (s.F.stretch R (s.wt n) q)) := by
  obtain ⟨x,h,t⟩ := s.total R P y wet T
  have quiet' : WQuiet n (s.residual (e.speaker T) x) := by
    intro i hi
    obtain ⟨u,eq,out⟩ := t i
    rw [quiet i hi, map_zero] at eq
    rw [out,show u = 0 from Subtype.ext eq, map_zero]
  constructor
  · rintro rfl; exact s.finish R P h quiet'
  · intro less done
    obtain ⟨u,eq,out⟩ := t n
    rw [← eq]
    filter_upwards [s.deficit R P less h quiet' (done _ T)] with q deep
    rw [out] at deep
    exact T.germ deep

lemma correction_mem {J I : Type} [CommRing J] [Fintype I]
    {U : Subring J} {x : WittVector p J} {a : I → WittVector p J}
    (h : ∀ i, x.coeff i ∈ U) (t : ∀ j i, (a j).coeff i ∈ U) (i) :
    (x - ∑ j, a j).coeff i ∈ U := by
  let y : WittVector p U := WittVector.mk p fun i => ⟨_,h i⟩
  let b := fun j => WittVector.mk p fun i => (⟨_,t j i⟩ : U)
  have eq := correction x a y b (RingHom.id _) U.subtype (fun _ => rfl) (fun _ _ => rfl) i
  rw [RingHom.id_apply] at eq
  rw [eq]; exact Subtype.coe_prop _

lemma error_mem {U : Subring (Wire (CPlus p) D)} {y : s.Stack}
    (h : ∀ f, (∀ d, Deep 0 (f d)) → baseWire f ∈ U)
    (t : ∀ j i, (y j).coeff i ∈ U) (i) :
    (s.error y).coeff i ∈ U := by
  refine correction_mem (fun i => ?_) t i
  rw [WittVector.map_coeff]
  apply h; intro d
  change Deep _ ((liftW _ _).coeff i)
  rw [coeff_liftW,Deep.zero_iff]
  exact Tilt.sharp_norm_le_one _

lemma error_center {y : s.Stack} (wet : s.Unspools R y e w) (i) :
    (e.plug R).play ((s.error y).coeff i) ∈ centerRing e w := by
  refine s.error_mem (U := (centerRing e w).comap (e.plug R).play)
    (fun f h => ?_) (fun j k => (wet j k).center) i
  change (e.plug R).play (fun _ => Signal.C f) ∈ centerRing e w
  rw [Plug.play_C]
  exact (e.vocal.cheap h).mono bot_le

end Scene

end BSD.H.Blot

/-!
## Successive drops
-/

namespace BSD.H.Blot

open BN BN.World

namespace Scene

variable {p : Nat.Primes} {D : Type} {s : Scene p D}

/-- Through digit n-1, build a splitting on precisely those digits.
Deploying these masks wets every component at the center and the
respective displaced points. -/
structure Draft (s : Scene p D) (n : ℕ) where
  N : ℕ
  page : Archive (CPlus p) D
  box : InBox s.F N page
  fee : Spin → ℝ
  y : s.Stack
  quiet : WQuiet n (s.error y)
  tail (j i) (h : n ≤ i) : (y j).coeff i = 0
  bound (j i) : (y j).coeff i ∈ cabinet s.F N
  deploy {ι : Type} {z : Zoom ι} {v : View (CPlus p) z} (e : Venue v D)
      (R : Spin) (P : Page) :
      Rate ⊥ (page.mount (e.plug R)) (page.base z) (fee R)
        (e.Already (s.spot R P)) ∧ s.Unspools R y e (page.mount (e.plug R))

section

variable {M J : Type} [CommRing M] {n : ℕ}

lemma sum_coeff_of_quiet (a : J → WittVector p M) (h : ∀ j, WQuiet n (a j))
    (t : Finset J) :
    (∑ j ∈ t, a j).coeff n = ∑ j ∈ t, (a j).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t ht ih =>
    rw [Finset.sum_insert ht, add_comm, (h i).coeff_add, ih, Finset.sum_insert ht, add_comm]

lemma renew [Fintype J] {x : WittVector p M} {a b : J → WittVector p M}
    (h : WQuiet n (x - ∑ j, a j)) (tail : ∀ j, (a j).coeff n = 0)
    (lo : ∀ j i, i < n → (b j).coeff i = (a j).coeff i)
    (hi : ∑ j, (b j).coeff n = (x - ∑ j, a j).coeff n) :
    WQuiet (n+1) (x - ∑ j, b j) := by
  have q (j) : WQuiet n (b j - a j) := wQuiet_sub.mpr (lo j)
  have r : WQuiet n ((x - ∑ j, a j) - ∑ j, (b j - a j)) := h.sub (.sum fun j _ => q j)
  rw [show x - ∑ j, b j = (x - ∑ j, a j) - ∑ j, (b j - a j) by
    rw [Finset.sum_sub_distrib]; abel]
  intro i ilt
  rcases (Nat.lt_succ_iff.mp ilt).eq_or_lt with rfl|lt
  · rw [r.coeff_of_sub,sum_coeff_of_quiet _ q,← hi]
    simp_rw [fun j => (q j).coeff_of_sub,tail,sub_zero,sub_self]
  · exact r i lt

end

namespace Draft

def empty (s : Scene p D) : Draft s 0 where
  N := 0
  page := .empty
  box := .empty
  fee := fun _ => 0
  y := fun _ => 0
  quiet _ h := by omega
  tail _ _ _ := by simp
  bound _ _ := by simp
  deploy _ _ _ := by
    rw [Archive.mount_empty,Archive.base_empty]
    refine ⟨Rate.empty,fun j i => ?_⟩
    simpa using Wet.zero

variable {n : ℕ} (a : Draft s n)

/-- Next mask testing the ordinary-coordinate residual. -/
def drop : Drop (CPlus p) D where
  form := s.F
  m := s.wt n
  pos := s.pos n
  N := a.N
  x := (s.error a.y).coeff n
  bound := s.error_mem (fun _ _ => baseWire_mem _) a.bound n

def update : s.Stack :=
  fun j => WittVector.mk p fun i =>
    if i = n then a.drop.output j else (a.y j).coeff i

lemma update_n (j) : (a.update j).coeff n = a.drop.output j := _root_.ite_eq_left rfl

lemma update_ne (j i) (ne : i ≠ n) :
    (a.update j).coeff i = (a.y j).coeff i := _root_.ite_eq_right ne

lemma update_quiet : WQuiet (n+1) (s.error a.update) := by
  refine renew a.quiet (fun j => a.tail j n le_rfl)
    (fun j i h => a.update_ne _ _ h.ne) ?_
  simp_rw [update_n]
  exact a.drop.sum_output

variable {ι : Type} {z : Zoom ι} {v : View (CPlus p) z} {e : Venue v D} {w : World v}

variable (e : Venue v D) (R : Spin) (P : Page)

lemma update_wet (wet : s.Unspools R a.y e w) :
    s.Unspools R a.update e (a.drop.page.mount (e.plug R) ++ w) := by
  intro j i
  by_cases h : i = n
  · subst i
    rw [update_n]
    exact a.drop.wet e R (s.error_center R wet n) j
  · rw [update_ne _ _ _ h]
    exact (wet j i).mono right

lemma next_rate (lt : n < s.k) :
    Rate (a.page.mount (e.plug R)) (a.drop.page.mount (e.plug R)) (a.drop.page.base z)
      (a.drop.fee R) (e.Already (s.spot R P)) := by
  have wet := (a.deploy e R P).2
  refine a.drop.rate e R P (a.box.trim e R) (s.error_center R wet n) ?_
  intro sound ok
  obtain ⟨T⟩ := sound.theater
  exact (s.transfer R P a.quiet wet T).2 lt ok

def next (lt : n < s.k) : Draft s (n+1) where
  N := a.drop.count
  page := a.drop.page ++ a.page
  box := a.drop.inBox.append (a.box.mono a.drop.le_count)
  fee := fun R => a.drop.fee R + a.fee R
  y := a.update
  quiet := a.update_quiet
  tail j i h := by
    rw [update_ne _ _ _ (by omega)]
    exact a.tail _ _ (by omega)
  bound j i := by
    by_cases h : i = n
    · subst i; rw [update_n]
      exact a.drop.output_mem _
    · rw [update_ne _ _ _ h]
      exact cabinet_mono a.drop.le_count (a.bound j i)
  deploy e R P := by
    rw [Archive.mount_append,Archive.base_append]
    obtain ⟨rate,wet⟩ := a.deploy e R P
    exact ⟨rate.step (a.next_rate e R P lt), a.update_wet e R wet⟩

lemma achieves (a : Draft s s.k) (R : Spin) (P : Page) :
    Detector (s.spot R P) (spun R a.page) := by
  refine detector (s.persistent R P) (s.closed R P) (s.dry_le R P)
    (a.fee R) (fun e => ?_)
  obtain ⟨rate,wet⟩ := a.deploy e R P
  exact ⟨rate,fun T => (s.transfer R P a.quiet wet T).1 rfl⟩

lemma make (s : Scene p D) {n} (l : n ≤ s.k) : Nonempty (Draft s n) := by
  induction n with
  | zero => exact ⟨empty s⟩
  | succ n ih =>
    obtain ⟨a⟩ := ih (by omega)
    exact ⟨a.next l⟩

end Draft

end Scene

variable {p : Nat.Primes} {D : Type}

theorem realize {f : Plane → ℝ}
    (hf : IsProfile f) (x : D → Ink p) (k : ℕ) :
    ∃ B : Reel Temp (CPlus p) D,
      (∃ s : Set Base, s.Finite ∧ ∀ t, (B t).On (Base.place '' s)) ∧
      ∀ (R : Base ≃ₗᵢ[ℝ] Base) (P : Page),
        Detector (fun A m => ∀ᵐ q ∂Lam,
          A.GDepth P q k (f (Span.map R.symm.toLinearIsometry q)) (m.font x))
          (Reel.map (fun _ => Space.map R) B) := by
  obtain ⟨F,rfl⟩ := form hf
  obtain ⟨c,hc⟩ := hf.bounded
  obtain ⟨h,hh⟩ := exists_wPrecise p k c
  obtain ⟨a⟩ := Scene.Draft.make ⟨F,x,k,h,fun q => hh.mono le_rfl (hc q)⟩ le_rfl
  exact ⟨_,⟨_,F.finite,a.box.on⟩,a.achieves⟩

end BSD.H.Blot

end OAI.NumberTheory.BirchSwinnertonDyer
