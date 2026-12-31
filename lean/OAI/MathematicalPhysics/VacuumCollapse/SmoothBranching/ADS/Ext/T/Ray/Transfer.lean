module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray.Codec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Changing charts on the graphs

Characteristic pullback by checking the tautological form. In particular
this works with graphs related by a mixed generator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped RealArith
open ZoomCalc Set Ultra

variable [Zoom]

def space (z : E) : C := fun i => z.1 i.succ

/-- Tautological form on the graph. -/
def tau (H : E → K) (z v : E) :=
  z.2 ⬝ᵥ space v - H z * v.1 0

/-- Asymmetric precursor of exterior derivative. -/
def pre (H : E → K) (z u v : E) :=
  u.2 ⬝ᵥ space v - difZ H z u * v.1 0

def exterior (H : E → K) (z u v : E) :=
  pre H z u v - pre H z v u

variable [ArcTheory] {H G : E → K} {z : E}

theorem dPhaseDot (h : HolAt H z) (v : E) :
    difZ H z v = v.1 0 * Plate.dt H z + space v ⬝ᵥ Plate.dx H z + v.2 ⬝ᵥ Plate.dp H z :=
  dPhase h v

theorem exterior_char (h : HolAt H z) (v) : exterior H z (Plate.charVec H z) v = 0 := by
  have vsp : space (Plate.charVec H z) = Plate.dp H z := funext fun _ => by
    simp [space,Plate.charVec]
  simp only [exterior,pre,dPhaseDot h,vsp]
  simp only [Plate.charVec,Fin.cons_zero,neg_dotProduct]
  rw [dotProduct_comm (Plate.dx H z) (space v),
    dotProduct_comm (Plate.dx H z) (Plate.dp H z)]
  ring

omit [ArcTheory] in
theorem radical {v : E} (h : ∀ u, exterior H z v u = 0) :
    v = v.1 0 • Plate.charVec H z := by
  refine Prod.ext ?_ ?_
  · funext i
    cases i using Fin.cases with
    | zero => simp [Plate.charVec]
    | succ i =>
      have e := h (0,Pi.single i 1)
      have vsp : space (0,Pi.single i 1) = 0 := rfl
      simp only [exterior,pre,vsp,dotProduct_zero,single_dotProduct] at e
      change 0 - _ * 0 - (1 * v.1 i.succ - _) = 0 at e
      simp [Plate.charVec,Plate.dp]
      linear_combination -e
  · funext i
    have e := h (Pi.single i.succ 1,0)
    have vsp : space (Pi.single i.succ 1,0) = Pi.single i 1 := by
      funext j; simp [space,Pi.single_apply]
    simp [exterior,pre,vsp] at e
    simp [Plate.charVec,Plate.dx]
    linear_combination e

omit [ArcTheory] in
theorem dSpace {φ : E → E} {u v} (h : HasDifZ φ z u v) :
    HasDifZ (fun y => space (φ y)) z u (space v) :=
  hasDifZ_pi_iff.mpr (fun _ => h.fst.apply _)

theorem dTau {φ ψ : E → E} {u v w}
    (h : HasDifZ φ z u v) (k : HasDifZ ψ z u w) (l : HolAt H (φ z)) :
    HasDifZ (fun y => tau H (φ y) (ψ y)) z u
      (pre H (φ z) v (ψ z) + tau H (φ z) w) := by
  apply ((h.snd.dotZ (dSpace k)).sub ((h.comp l).mul (k.fst.apply 0))).congr_value
  unfold tau pre
  ring

theorem exterior_pull {φ : E → E} (f : HolAt φ z) (h : HolAt H z) (g : HolAt G (φ z))
    (a : K) {A : E → K} (k : HolAt A z)
    (pull : ∀ᶠ x in nhdsZ z, ∀ v, tau G (φ x) (difZ φ x v) =
      a * tau H x v + difZ A x v) (u v) :
    exterior G (φ z) (difZ φ z u) (difZ φ z v) = a * exterior H z u v := by
  have d (u v : E) :
      pre G (φ z) (difZ φ z u) (difZ φ z v) + tau G (φ z) (difZ (fun y => difZ φ y v) z u)
        = a * pre H z u v + difZ (fun y => difZ A y v) z u := by
    have r := dTau (u := u) HasDifZ.id (.const v) h
    have tz : tau H z 0 = 0 := by simp [tau,show space 0 = 0 from rfl]
    rw [tz,add_zero] at r
    have p := ((HasDifZ.const a).mul r).add ((k.holAt_difZ_const v).hasDifZ u)
    rw [zero_mul,zero_add] at p
    exact ((dTau (f.hasDifZ _) ((f.holAt_difZ_const v).hasDifZ u) g).congr
      (pull.mono (fun _ e => e v))).uniq p
  have v₁ := d u v
  rw [f.difZ_comm,k.difZ_comm] at v₁
  unfold exterior
  linear_combination v₁ - d v u

theorem char_pull {φ : E → E} (f : HolAt φ z) (h : HolAt H z) (g : HolAt G (φ z))
    {a b : K} (na : a ≠ 0) (nb : b ≠ 0) {A : E → K} (k : HolAt A z)
    (pull : ∀ᶠ x in nhdsZ z, ∀ v, tau G (φ x) (difZ φ x v) =
      a * tau H x v + difZ A x v)
    (time : ∀ v, (difZ φ z v).1 0 = b * v.1 0) :
    difZ φ z (Plate.charVec H z) = b • Plate.charVec G (φ z) := by
  have r := exterior_pull f h g a k pull
  let L : E →ₗ[K] E :=
    { toFun := difZ φ z
      map_add' := f.difZ_dir_add
      map_smul' := f.difZ_dir_smul }
  have surj : Function.Surjective L := by
    apply LinearMap.surjective_of_injective
    apply (injective_iff_map_eq_zero L).mpr
    intro v e
    change difZ φ z v = 0 at e
    have t := time v
    rw [e] at t
    have p := (mul_eq_zero.mp t.symm).resolve_left nb
    have m u : exterior H z v u = 0 := by
      apply (mul_eq_zero.mp _).resolve_left na
      rw [← r,e,exterior,pre,dPhaseDot g]
      simp [pre,show space 0 = 0 from rfl]
    rw [radical m,p,zero_smul]
  have m v : exterior G (φ z) (difZ φ z (Plate.charVec H z)) v = 0 := by
    obtain ⟨u,e⟩ := surj v
    rw [← (show difZ φ z u = v from e),r,exterior_char h,mul_zero]
  rw [radical m,time, show (Plate.charVec H z).1 0 = 1 from by simp [Plate.charVec],mul_one]

theorem drift_pull {φ : E → E} (f : HolAt φ z) {b : K}
    (push : difZ φ z (Plate.charVec H z) = b • Plate.charVec G (φ z))
    {Y : E → K} (y : HolAt Y (φ z)) :
    Plate.drift H (fun x => Y (φ x)) z = b * Plate.drift G Y (φ z) := by
  rw [Plate.drift, ((f.hasDifZ _).comp y).difZ,push,y.difZ_dir_smul]
  rfl

/-! ### Mixed generating function -/

theorem hol_dp (h : HolAt H z) : HolAt (Plate.dp H) z :=
  holAt_pi_iff.mpr (fun _ => h.holAt_difZ_const _)

theorem hol_dst (h : HolAt H z) : HolAt (Plate.dst H) z := by
  apply (HolAt.id.fst.add (holAt_pi_iff.mpr _)).pair HolAt.id.snd
  intro i
  cases i using Fin.cases
  · simpa using HolAt.const (x := z) (0 : K)
  · simp only [Fin.cons_succ]
    exact (hol_dp h).apply _

omit [ArcTheory] in
theorem hol_space : HolAt space z :=
  holAt_pi_iff.mpr (fun _ => HolAt.id.fst.apply _)

theorem char_mix {S : E → K} {m : E → E} (hm : HolAt m z) (s : HolAt S (m z))
    (h : HolAt H z) (g : HolAt G (Plate.dst S (m z)))
    (pos : ∀ x, (m x).1 = x.1)
    (match_near : ∀ᶠ x in nhdsZ z,
      Plate.src S (m x) = x ∧ H x = G (Plate.dst S (m x)) - Plate.dt S (m x)) :
    difZ (fun x => Plate.dst S (m x)) z (Plate.charVec H z) =
      (1 : K) • Plate.charVec G (Plate.dst S (m z)) := by
  let φ x := Plate.dst S (m x)
  let d x := space (φ x) - space x
  let A x := (m x).2 ⬝ᵥ d x - S (m x)
  have f : HolAt φ z := (hol_dst s).comp hm
  have k : HolAt A z :=
    (hm.snd.dotZ ((hol_space.comp f).sub hol_space)).sub (s.comp hm)
  have t {x} (a : HolAt φ x) (v) : (difZ φ x v).1 0 = v.1 0 := by
    apply ((a.hasDifZ v).fst.apply 0).uniq
    simp only [φ,Plate.dst,pos,Pi.add_apply,Fin.cons_zero,add_zero]
    exact HasDifZ.id.fst.apply 0
  apply char_pull f h g one_ne_zero one_ne_zero k _ (fun v => by rw [one_mul,t f])
  filter_upwards [match_near,hm.eventually,f.eventually,
    hm.contAtZ.tendsto.eventually s.eventually] with x e b c a
  intro v
  have u := b.hasDifZ v
  have l : (difZ m x v).1 = v.1 := u.fst.uniq (by
    simp only [pos]; exact HasDifZ.id.fst)
  have D := ((u.snd.dotZ ((dSpace (c.hasDifZ v)).sub (dSpace HasDifZ.id))).sub
    (u.comp a)).difZ
  have eq : space (φ x) - space x = Plate.dp S (m x) := by
    funext i; simp [space,φ,Plate.dst,pos]
  rw [show difZ A x v = _ from D,dPhaseDot a,l,show space (difZ m x v) = space v by
      unfold space; rw [l],eq]
  have p := congrArg Prod.snd e.1.symm
  change x.2 = (m x).2 + Plate.dx S (m x) at p
  rw [tau,t c,tau,e.2,p, show (φ x).2 = (m x).2 from rfl,
    dotProduct_sub,add_dotProduct,dotProduct_comm _ (Plate.dx S (m x))]
  dsimp only [φ]
  ring

section
omit [ArcTheory]

/-- Replacing the momentum component. -/
def inject {F : Type} (z : DeckPt F) (p : Triple F) : DeckPt F := (z.1,p)

def forward (S : E → K) (z : E) (p : C) :=
  z.2 - Plate.dx S (inject z p)

def front : Set C := {p | 0 < p 0}

def seek (S : E → K) (z : E) := fixedZ (forward S z) front

def gate (S : E → K) (z : E) := inject z (seek S z)

def exitPoint (S : E → K) (z : E) := Plate.dst S (gate S z)

def undo (S H : E → K) (z : E) := H (exitPoint S z) - Plate.dt S (gate S z)

/-- Rendering the derivative of a stored generator. -/
structure Strand where
  dx : DeckPt ℝ → Triple ℝ
  dp : DeckPt ℝ → Triple ℝ
  dt : DeckPt ℝ → ℝ

namespace Strand
variable (r : Strand)

def seek (z : DeckPt ℝ) :=
  Render.fixed (fun p => z.2 - r.dx (inject z p)) z.2
def gate (z : DeckPt ℝ) := inject z (r.seek z)
def exitPoint (z : DeckPt ℝ) : DeckPt ℝ :=
  (z.1 + Fin.cons 0 (r.dp (r.gate z)), r.seek z)
def undo (H : DeckPt ℝ → ℝ) (z : DeckPt ℝ) :=
  H (r.exitPoint z) - r.dt (r.gate z)

end Strand

structure Woven (s : Rig K) (w : ℝ) (S : E → K) (r : Hy Strand) : Prop where
  conic : Conic S
  deck : Deck s S
  fair : ∀ ⦃z⦄ {p : ℝ}, w ≤ p → Zone p z → 0 < P z → FairZ (10^20*p) z S
  dx : ∀ ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄, Reads z y → 0 < P z →
    Reads (Plate.dx S z) (r.dx y)
  dp : ∀ ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄, Reads z y → 0 < P z →
    Reads (Plate.dp S z) (r.dp y)
  dt : ∀ ⦃z : E⦄ ⦃y : Hy (DeckPt ℝ)⦄, Reads z y → 0 < P z →
    Reads (Plate.dt S z) (r.dt y)
  outer : ∀ z, 0 < P z → ¬ s.Table 2 z →
    Plate.dx S z = 0 ∧ Plate.dp S z = 0 ∧ Plate.dt S z = 0
  near : ∀ z, 0 < P z → Cart.size (Plate.dx S z) ≤ P z / 100
  lip : ∀ z, SizeLip (1/2) (fun p => Plate.dx S (inject z p)) front

end

namespace Woven
variable [GenericTheory]
variable {s : Rig K} {w : ℝ} {S : E → K} {r : Hy Strand} (h : Woven s w S r)
set_option linter.unusedSectionVars false

theorem coord (p : C) (i) : |p i| ≤ Cart.size p :=
  by
    let a : Cart.Index C := ⟨i,()⟩
    have v := Cart.abs_coord_le_size p a
    exact v

def cell (z : E) : Set C := {p | Cart.size (p - z.2) ≤ P z / 4}

theorem seed (k : 0 < P z) : z.2 ∈ cell z := by
  simp only [cell,mem_ofPred,sub_self,Cart.size_zero]
  positivity

theorem bounds {p} (k : 0 < P z) (m : p ∈ cell z) : 0 < p 0 ∧ P z ≤ 2*p 0 ∧ p 0 ≤ 2*P z := by
  have v : |p 0 - P z| ≤ P z / 4 := (coord (p-z.2) 0).trans m
  rw [abs_le] at v
  exact ⟨by linarith,by linarith,by linarith⟩

include h

theorem forwardLip (z) : SizeLip (1/2) (forward S z) front := by
  intro p m q n
  rw [forward,forward,sub_sub_sub_cancel_left]
  rw [← neg_sub (Plate.dx S (inject z p)),Cart.size_neg]
  exact (h.lip z).bound m n

theorem shrink (z) : ShrinksZ (forward S z) front :=
  (h.forwardLip z).shrinks (by norm_num)

theorem guard (k : 0 < P z) : GuardZ (forward S z '' cell z) (cell z) := by
  apply (GuardZ.ball z.2 _).mono_left
  rintro _ ⟨p,m,rfl⟩
  obtain ⟨v,_,l⟩ := bounds k m
  simp only [mem_ofPred,forward,sub_right_comm z.2 _ z.2,sub_self,zero_sub,Cart.size_neg]
  exact (h.near (inject z p) v).trans_lt (show p 0 / 100 < P z / 4 from by linarith)

theorem model {y : Hy (DeckPt ℝ)} (l : Reads z y) :
    ModelsOn (forward S z) (fun p => y.2 - r.dx (inject y p)) front := by
  intro p m a v
  exact l.snd.sub (h.dx (l.fst.pair v) m)

theorem solution {y : Hy (DeckPt ℝ)} (l : Reads z y) (k : 0 < P z) :
    seek S z ∈ cell z ∧ forward S z (seek S z) = seek S z ∧
      Reads (seek S z) (r.seek y) :=
  have i : cell z ⊆ front := fun _ m => (bounds k m).1
  (h.shrink z).spec_render i (h.guard k) ((h.model l).mono i) (seed k) l.snd

theorem mem (k : 0 < P z) : seek S z ∈ cell z := (h.solution (.rep z) k).1

theorem fixed (k : 0 < P z) : forward S z (seek S z) = seek S z :=
  (h.solution (.rep z) k).2.1

theorem sought {p} (m : p ∈ front) (e : forward S z p = p) :
    seek S z = p := (h.shrink z).eq m e

theorem gate_pos (k : 0 < P z) : 0 < P (gate S z) := (bounds k (h.mem k)).1

theorem exit_pos (k : 0 < P z) : 0 < P (exitPoint S z) := h.gate_pos k

theorem gate_src (k : 0 < P z) : Plate.src S (gate S z) = z :=
  Prod.ext rfl (sub_eq_iff_eq_add.mp (h.fixed k)).symm

theorem gateRead {y : Hy (DeckPt ℝ)} (l : Reads z y) (k : 0 < P z) :
    Reads (gate S z) (r.gate y) :=
  l.fst.pair (h.solution l k).2.2

theorem exitRead {y : Hy (DeckPt ℝ)} (l : Reads z y) (k : 0 < P z) :
    Reads (exitPoint S z) (r.exitPoint y) := by
  have p := h.dp (h.gateRead l k) (h.gate_pos k)
  unfold exitPoint Strand.exitPoint Plate.dst
  refine (l.fst.add ?_).pair (h.solution l k).2.2
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]; exact .zero
  · simp only [Fin.cons_succ]; exact p _

variable {p : ℝ}

/-- Momentum displacement control in actual size lets us stay in
the same price zone before doing width calculations. -/
theorem gateZone (u : Zone p z) (k : 0 < P z) : Zone p (gate S z) := by
  have v := h.mem k
  obtain ⟨a,b,_⟩ := bounds k v
  refine ⟨u.nonneg,u.radial,?_,?_⟩
  · have d : Price (-p) (seek S z - z.2) := fun i =>
      u.PFair.price.of_abs_le (((coord _ i).trans v).trans
        ((show P z / 4 ≤ P z by linarith).trans (le_abs_self _)))
    change Price (-p) (seek S z)
    simpa using d.add u.mom
  · have d : Low p (P z / 2) := by simpa using u.low.div (.ofNat 2) (by norm_num)
    apply d.of_abs_le
    change _ ≤ |seek S z 0|
    rw [abs_of_pos a,abs_of_pos (by positivity)]
    linarith

omit h in
theorem cheap_single {ι : Type} [DecidableEq ι] (i : ι) :
    Price 0 (Pi.single i 1 : ι → K) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem dxFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (2*(10^20*p)) z (Plate.dx S) :=
  .pi' (fun _ => (h.fair l u k).dif ((cheap_single _).pair .zero))

theorem dpFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (2*(10^20*p)) z (Plate.dp S) :=
  .pi' (fun _ => (h.fair l u k).dif (.pair .zero (cheap_single _)))

theorem dtFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (2*(10^20*p)) z (Plate.dt S) :=
  (h.fair l u k).dif ((cheap_single _).pair .zero)

theorem forwardFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (10^21*p) (z,seek S z) (Function.uncurry (forward S)) := by
  have m := Moves.id (x := (z,seek S z)) le_rfl
  exact ((m.fst.thenFair u.momFair).minus ((m.fst.fst.pair m.snd).thenFair
    (h.dxFair l (h.gateZone u k) (h.gate_pos k)))).mono (by rarith [u.nonneg])

theorem seekFair (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (10^22*p) z (seek S) := by
  have v := h.forwardFair l u k
  have m : disc (10^21*p) (seek S z) ⊆ front := by
    intro a b
    have v' := h.gateZone u k
    apply v'.discPos (y := inject z a) (h.gate_pos k)
    rw [disc_prod]
    exact ⟨mem_disc_self,disc_anti (by rarith [u.nonneg]) b⟩
  have weak y (b : y ∈ disc (10^22*p) z) :
      WeakDisc (10^21*p) (forward S y) (seek S z) := by
    apply WeakDisc.of_real ((h.model (.rep y)).lifts.mono m)
      (d := 1/2) _ (by norm_num) (by norm_num)
    · have x := v.mapsTo (q := 10^21*p) (by rarith [u.nonneg])
      change MapsTo _ _ (disc _ (forward S z (seek S z))) at x
      rw [h.fixed k] at x
      exact x (x := (y, seek S z)) (by
        rw [disc_prod]
        exact ⟨disc_anti (by rarith [u.nonneg]) b,mem_disc_self⟩)
    · simpa [map_ofNat] using (h.forwardLip y).mono m
  have hol := WeakDisc.hol_fixedZ weak (.const _) (v.hol.mono (by
    intro a b
    rw [disc_prod]
    exact ⟨disc_anti (by rarith [u.nonneg]) b.1,b.2⟩))
  refine ⟨by rarith [u.nonneg], hol.congr (fun y b =>
    (h.sought (m (weak y b).mem) (weak y b).fixed).symm), fun y b => ?_⟩
  have d := disc_anti (show p ≤ 10^22*p by rarith [u.nonneg]) b
  exact (h.gateZone (u.onDisc d) (u.discPos k d)).mom.mono (by rarith [u.nonneg])

theorem gateMoves (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    Moves (10^22*p) z (gate S) :=
  (Moves.id (by rarith [u.nonneg])).fst.pair (h.seekFair l u k).moves

theorem exitOffset (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    FairZ (10^23*p) z (fun y => (Fin.cons 0 (Plate.dp S (gate S y)) : Fin 4 → K)) := by
  apply FairZ.pi'
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]
    exact FairZ.zero.mono (by rarith [u.nonneg])
  · simp only [Fin.cons_succ]
    exact (((h.gateMoves l u k).thenFair (h.dpFair l (h.gateZone u k)
      (h.gate_pos k))).apply _).mono (by rarith [u.nonneg])

theorem exitMoves (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    Moves (10^23*p) z (exitPoint S) := by
  have g := (h.gateMoves l u k).mono (show _ ≤ 10^23*p by rarith [u.nonneg])
  exact (g.fst.add (h.exitOffset l u k).moves).pair g.snd

theorem exitZone (l : w ≤ p) (u : Zone p z) (k : 0 < P z) :
    Zone (10^23*p) (exitPoint S z) := by
  have g := (h.gateZone u k).mono (show _ ≤ 10^23*p by rarith [u.nonneg])
  exact ⟨g.nonneg,g.radial.add ((h.exitOffset l u k).price.apply _),g.mom,g.low⟩

theorem gateHol (k : 0 < P z) : HolAt (gate S) z := by
  obtain ⟨_,l,u⟩ := Zone.exists_ge k.ne' w
  exact ⟨_, (h.gateMoves l u k).hol⟩

theorem hol (k : 0 < P z) : HolAt S z := by
  obtain ⟨_,l,u⟩ := Zone.exists_ge k.ne' w
  exact (h.fair l u k).holAt

end Woven

/-! ### Deck and conic laws -/

theorem move_derive (hol : ∀ z, 0 < P z → HolAt H z)
    (a b c) (e : ∀ x, 0 < P x → H (move a b c x) = H x)
    (k : 0 < P z) (v : E) :
    difZ H (move a b c z) v = difZ H z v := by
  have d : HasDifZ (move a b c) z v v :=
    ((HasDifZ.id.fst.add (.const _)).congr_value (add_zero _)).pair HasDifZ.id.snd
  exact ((d.comp (hol _ k)).congr ((Cipher.near_P k).mono e)).difZ.symm

theorem Deck.derive {s : Rig K} (h : Deck s H) (hol : ∀ z, 0 < P z → HolAt H z)
    {a} (m : CartInt a) (k : 0 < P z) :
    Plate.dx H (s.act a z) = Plate.dx H z ∧ Plate.dp H (s.act a z) = Plate.dp H z ∧
      Plate.dt H (s.act a z) = Plate.dt H z := by
  have d (v : E) : difZ H (s.act a z) v = difZ H z v :=
    move_derive hol _ _ _ (fun _ q => h q m) k v
  exact ⟨funext (fun _ => d _), funext (fun _ => d _), d _⟩

theorem Conic.dzoom (h : Conic H) (hol : ∀ z, 0 < P z → HolAt H z)
    (k : 0 < P z) {r} (l : 0 < r) (v) :
    difZ H (Plate.zoom r z) (Plate.zoom r v) = r * difZ H z v := by
  have d : HasDifZ (Plate.zoom r) z v (Plate.zoom r v) :=
    HasDifZ.id.fst.pair (((HasDifZ.const r).smul' HasDifZ.id.snd).congr_value (by simp))
  have e := ((HasDifZ.const r).mul ((hol z k).hasDifZ v))
  rw [zero_mul,zero_add] at e
  exact ((d.comp (hol _ (mul_pos l k))).congr
    ((Cipher.near_P k).mono (fun _ p => h p l))).uniq e

theorem Conic.derive (h : Conic H) (hol : ∀ z, 0 < P z → HolAt H z)
    (k : 0 < P z) {r} (l : 0 < r) :
    Plate.dx H (Plate.zoom r z) = r • Plate.dx H z ∧
    Plate.dp H (Plate.zoom r z) = Plate.dp H z ∧
    Plate.dt H (Plate.zoom r z) = r * Plate.dt H z := by
  have d x : difZ H (Plate.zoom r z) (x,0) = r * difZ H z (x,0) := by
    simpa only [Plate.zoom,smul_zero] using h.dzoom hol k l (x,0)
  refine ⟨funext (fun _ => d _),?_,d _⟩
  funext i
  apply mul_left_cancel₀ l.ne'
  rw [Plate.dp,Plate.dp,← h.dzoom hol k l,← smul_eq_mul,← (hol (Plate.zoom r z) (mul_pos l k)).difZ_dir_smul]
  simp [Plate.zoom]

namespace Woven
variable [GenericTheory]
variable {s : Rig K} {w : ℝ} {S : E → K} {r : Hy Strand} (h : Woven s w S r)
include h

theorem exit_zoom (k : 0 < P z) {x} (l : 0 < x) :
    exitPoint S (Plate.zoom x z) = Plate.zoom x (exitPoint S z) ∧
    Plate.dt S (gate S (Plate.zoom x z)) = x * Plate.dt S (gate S z) := by
  obtain ⟨a,b,c⟩ := h.conic.derive (fun _ => h.hol) (h.gate_pos k) l
  have e : gate S (Plate.zoom x z) = Plate.zoom x (gate S z) := by
    refine Prod.ext rfl (h.sought (p := x • seek S z) (mul_pos l (h.gate_pos k)) ?_)
    change x • z.2 - Plate.dx S (Plate.zoom x (gate S z)) = _
    rw [a, ← smul_sub]
    exact congrArg (x • ·) (h.fixed k)
  rw [exitPoint,e,Plate.dst,b]
  exact ⟨rfl,c⟩

theorem exit_act (k : 0 < P z) {x} (l : CartInt x) :
    exitPoint S (s.act x z) = s.act x (exitPoint S z) ∧
    Plate.dt S (gate S (s.act x z)) = Plate.dt S (gate S z) := by
  obtain ⟨a,b,c⟩ := h.deck.derive (fun _ => h.hol) l (h.gate_pos k)
  have e : gate S (s.act x z) = s.act x (gate S z) := by
    refine Prod.ext rfl (h.sought (p := seek S z) (h.gate_pos k) ?_)
    change z.2 - Plate.dx S (s.act x (gate S z)) = _
    rw [a]
    exact h.fixed k
  rw [exitPoint,e,Plate.dst,b]
  refine ⟨?_,c⟩
  simp only [exitPoint,Plate.dst,Rig.act,Rig.translate,move]
  rw [add_right_comm]

theorem exit_outer (k : 0 < P z) (v : ¬ s.Table 2 z) :
    exitPoint S z = z ∧ Plate.dt S (gate S z) = 0 := by
  obtain ⟨a,b,c⟩ := h.outer z k v
  have e : gate S z = z :=
    Prod.ext rfl (h.sought (p := z.2) k (by change z.2 - Plate.dx S z = _; rw [a,sub_zero]))
  rw [exitPoint,e,Plate.dst,b]
  refine ⟨?_,c⟩
  have u : (Fin.cons 0 0 : Fin 4 → K) = 0 := by
    funext i; cases i using Fin.cases <;> simp
  rw [u,add_zero]

variable {c d : ℝ} {a : Hy (DeckPt ℝ → ℝ)}

theorem viaFair (u : Song s w c H a)
    (fee : ∀ p : ℝ, 0 ≤ p → c * (10^23*p) + 10^25*p ≤ d*p)
    {p} (l : w ≤ p) (m : Zone p z) (k : 0 < P z) :
    FairZ (d*p) z (fun y => H (exitPoint S y)) ∧ FairZ (d*p) z (undo S H) := by
  have v := (h.exitMoves l m k).thenFair
    (u.fair (by rarith [l,m.nonneg]) (h.exitZone l m k) (h.exit_pos k))
  have t := (h.gateMoves l m k).thenFair
    (h.dtFair l (h.gateZone m k) (h.gate_pos k))
  exact ⟨v.mono (by rarith [fee p m.nonneg,m.nonneg]),
    (v.minus t).mono (by rarith [fee p m.nonneg,m.nonneg])⟩

theorem via (u : Song s w c H a)
    (fee : ∀ p : ℝ, 0 ≤ p → c * (10^23*p) + 10^25*p ≤ d*p) :
    Song s w d (fun z => H (exitPoint S z)) (fun y => a (r.exitPoint y)) where
  conic _ _ k l := by dsimp only; rw [(h.exit_zoom k l).1,u.conic (h.exit_pos k) l]
  deck _ k _ m := by dsimp only; rw [(h.exit_act k m).1,u.deck (h.exit_pos k) m]
  read _ _ l k := u.read (h.exitRead l k) (h.exit_pos k)
  fair _ := by intro _ l m k; exact (h.viaFair u fee l m k).1

theorem back (u : Song s w c H a)
    (fee : ∀ p : ℝ, 0 ≤ p → c * (10^23*p) + 10^25*p ≤ d*p) :
    Song s w d (undo S H) (r.undo a) where
  conic _ _ k l := by
    rw [undo,undo,(h.exit_zoom k l).1,u.conic (h.exit_pos k) l,(h.exit_zoom k l).2,mul_sub]
  deck _ k _ m := by
    rw [undo,undo,(h.exit_act k m).1,u.deck (h.exit_pos k) m,(h.exit_act k m).2]
  read _ _ l k := (u.read (h.exitRead l k) (h.exit_pos k)).sub
    (h.dt (h.gateRead l k) (h.gate_pos k))
  fair _ := by intro _ l m k; exact (h.viaFair u fee l m k).2

theorem drift (k : 0 < P z) (v : HolAt H (exitPoint S z)) (b : HolAt (undo S H) z)
    (u : HolAt G (exitPoint S z)) :
    Plate.drift (undo S H) (fun z => G (exitPoint S z)) z =
      Plate.drift H G (exitPoint S z) := by
  have push := char_mix (h.gateHol k) (h.hol (h.gate_pos k)) b v (fun _ => rfl)
    ((Cipher.near_P k).mono (fun _ t => ⟨h.gate_src t,rfl⟩))
  have e := drift_pull ((hol_dst (h.hol (h.gate_pos k))).comp (h.gateHol k)) push u
  rw [one_mul] at e
  exact e

end Woven

/-! ### Both generators -/

structure Pairing (s : Rig K) (w fee : ℝ) (lo : K) (H Y : E → K)
    (a b : Hy (DeckPt ℝ → ℝ)) : Prop where
  graph : Song s w fee H a
  integral : Song s w fee Y b
  drift : ∀ z, 0 < P z → Plate.drift H Y z = 0
  lower : ∀ z, 0 < P z → lo * P z ≤ Y z
  outer : ∀ z, 0 < P z → ¬ s.Table 2 z → ToricAt H z ∧ Y z = P z

variable [GenericTheory] {s : Rig K} {w : ℝ}

theorem Pairing.back {c d : ℝ} {lo lo' : K} {a b : Hy (DeckPt ℝ → ℝ)}
    (u : Pairing s w c lo H G a b) {S : E → K} {r : Hy Strand} (h : Woven s w S r)
    (v : 0 < lo') (e : 2*lo' ≤ lo)
    (fee : ∀ p : ℝ, 0 ≤ p → c * (10^23*p) + 10^25*p ≤ d*p) :
    Pairing s w d lo' (undo S H) (fun z => G (exitPoint S z))
      (r.undo a) (fun y => b (r.exitPoint y)) where
  graph := h.back u.graph fee
  integral := h.via u.integral fee
  drift z k := (h.drift k (u.graph.hol (h.exit_pos k)) ((h.back u.graph fee).hol k)
    (u.integral.hol (h.exit_pos k))).trans (u.drift _ (h.exit_pos k))
  lower z k := by
    have m : P z ≤ 2*P (exitPoint S z) := (Woven.bounds k (h.mem k)).2.1
    exact (mul_le_mul_of_nonneg_left m v.le).trans
      (by rw [← mul_assoc,mul_comm lo' 2]; exact
        (mul_le_mul_of_nonneg_right e (h.exit_pos k).le).trans (u.lower _ (h.exit_pos k)))
  outer z k off := by
    obtain ⟨t,y⟩ := u.outer z k off
    obtain ⟨m,n⟩ := h.exit_outer k off
    constructor
    · intro q x
      obtain ⟨a,b⟩ := h.exit_outer (z := move q x 0 z) k (by rwa [Rig.table_move])
      rw [undo,undo,m,n,a,b,t]
    · simpa only [m]

/-- All the payload for decoding a cylinder. -/
structure Reel where
  score : Score
  first : Strand
  second : Strand

def Reel.graph (r : Reel) := r.first.undo (r.second.undo r.score.H)
def Reel.Y (r : Reel) (z : DeckPt ℝ) :=
  r.score.Y (r.second.exitPoint (r.first.exitPoint z))

structure Octave (s : Rig K) (w : ℝ) (g : Sheet) (r : Hy Reel) : Prop where
  opus : Opus s w g r.score
  first : Woven s w g.first r.first
  second : Woven s w g.second r.second

variable [IntegrationTheory] [ElemTheory] [RenderIntegrationTheory] [TransferTheory]
variable [FilterTheory] [FourierTheory]

def Sheet.graph (g : Sheet) (s : Rig K) (bin : C) : E → K :=
  undo g.first (undo g.second ((Cipher.bell s g bin).H s g))

def Sheet.Y (g : Sheet) (s : Rig K) (bin : C) (z : E) : K :=
  (Cipher.bell s g bin).Y (exitPoint g.second (exitPoint g.first z))

theorem Octave.decode {g : Sheet} {r : Hy Reel} (h : Octave s w g r) :
    let H := g.graph s (Score.bin r.score)
    let Y := g.Y s (Score.bin r.score)
    Pairing s w (10^100*10^40) (s.t^4002) H Y r.graph r.Y ∧
      (g.Normal s → ∀ F, g.Matches s F → ∀ z, 0 < P z → s.Table 5 z → H z = F z) := by
  have b := h.opus.clean.bd
  have d := h.opus.duet
  have a : Pairing s w (10^80) (s.t^4001) _ _ _ _ :=
    ⟨d.first,d.second,d.drift,d.lower,fun z k off =>
      d.outer z k (fun t => off (b.table_mono t (by norm_num)))⟩
  have v : 0 < s.t^4002 := pow_pos b.t_pos _
  have e : 2*(2*s.t^4002) ≤ s.t^4001 := by
    have m : 2*2*s.t ≤ 1 := by linarith [b.small]
    rw [show 4002 = 1+4001 from rfl,pow_add,pow_one,← mul_assoc,← mul_assoc]
    exact mul_le_of_le_one_left (pow_pos b.t_pos _).le m
  have f := a.back h.second (d := 10^110) (mul_pos (by norm_num) v) e
    (fun p l => by rarith [l])
  refine ⟨f.back h.first v le_rfl (fun p l => by rarith [l]),?_⟩
  intro n F matchF z k t
  have p := h.first.exit_pos k
  rw [Sheet.graph,undo,undo,h.opus.exact_graph n (h.second.exit_pos p)]
  have q := matchF (gate g.first z) (gate g.second (exitPoint g.first z))
    (h.first.gate_pos k) (h.second.gate_pos p)
    (by rwa [h.first.gate_src k]) (by rwa [h.first.gate_src k]) (h.second.gate_src p).symm
  rw [h.first.gate_src k] at q
  exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mpr q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ray
