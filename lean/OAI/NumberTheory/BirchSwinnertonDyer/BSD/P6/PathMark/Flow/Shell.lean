module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow.Reed

/-!
# Total frames give fiber frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow

open BSD.Plate BSD.Common.TruncPath

variable {X : Type} [TopologicalSpace X] {M : Stage X} {R : Scale M}
  {A B Z : DG} {a b : X} {d : ℕ}

/-- Specialization at a fiber, with target flag. -/
structure Shell (T : Beat R A) (F : Submodule ℂ (P ℂ d a b)) where
  C : DG
  [mod : Module ℂ C]
  [lin : C.Linear ℂ]
  port : Port C
  linear : port.per.Linear ℂ
  sp : A.Hom C
  vanish (u) : M.dR.Deg 1 u → ∀ v, sp (T.r u v) = 0
  high (p) (v) (h) : v ∈ T.f p → port.per (C.cl (sp v) h) ∈ port.F p
  pair : port.H →ₗ[ℂ] Module.Dual ℂ (P ℂ d a b)
  left : ∀ x ∈ port.D 0, (∀ y, pair x y = 0) → x = 0
  right : ∀ y, (∀ x ∈ port.D 0, pair x y = 0) → y = 0
  flag (y) : y ∈ F ↔ ∀ x ∈ port.D 0, x ∈ port.F 1 → pair x y = 0

attribute [instance] Shell.mod Shell.lin

variable {T : Beat R A} {U : Beat R B}
  {F : Submodule ℂ (P ℂ d a b)} {G : Submodule ℂ (P ℂ (d+1) a b)}

namespace Shell

variable (L : Shell T F) (s : Score T d)

lemma cycle (i) : L.C.Cycle (L.sp (s.e i)) := by
  rw [DG.Cycle, DG.Hom.d_apply₀, s.song.sing, map_sum]
  exact Finset.sum_eq_zero fun j _ => L.vanish _ (s.W.deg i j) _

def basis (i) := L.port.per (L.C.cl _ (L.cycle s i))

lemma mem (i) : L.basis s i ∈ L.port.D 0 :=
  L.port.per.deg₀ ((L.sp.deg₀ (s.song.deg i)).cl _)

lemma mark (i) (p) (h : p ≤ s.tag.fuel i) : L.basis s i ∈ L.port.F p :=
  L.port.anti h (L.high _ _ _ (s.mark i))

def capture : Capture (P ℂ d a b) s.I :=
  LinearMap.pi (fun i => L.pair (L.basis s i))

structure Plays : Prop where
  staff : Staff (L.port.D 0) L.port.F s.tag.fuel (L.basis s)
  level (n) : n ≤ d → ∀ x, x ∈ length n ↔ ∀ i, s.tag.level i < n → L.capture s x i = 0

theorem chart (h : L.Plays s) : Chart s.tag length F (L.capture s) := by
  have bij := h.staff.bij L.pair (fun x _ => L.port.ground x) L.left L.right
  refine ⟨bij, ?_, ?_⟩
  · intro n x
    by_cases le : n ≤ d
    · exact h.level _ le x
    have e : (length n : Submodule ℂ (P ℂ d a b)) = ⊥ := bot_unique (by
      rw [← length_end]; exact length_anti (by omega))
    rw [e, Submodule.mem_bot]
    refine ⟨by rintro rfl; simp, fun k => bij.1 ?_⟩
    rw [map_zero]
    exact funext fun i => k i ((s.top i).trans_lt (by omega))
  · intro x
    rw [L.flag]
    exact (h.staff.zero L.pair x 1).symm

end Shell

structure Clef (S : Stair T U Z) (K : Port A) (L : Shell T F) (N : Shell U G) where
  incl : L.port.H →ₗ[ℂ] N.port.H
  proj : N.port.H →ₗ[ℂ] K.H
  inj : ∀ x ∈ L.port.D 0, incl x = 0 → x = 0
  into : ∀ x ∈ L.port.D 0, proj (incl x) = 0
  onto : ∀ y ∈ N.port.D 0, proj y = 0 → ∃ x ∈ L.port.D 0, incl x = y
  mh : L.port.mh.Into N.port.mh incl
  maps : ∀ y ∈ N.port.D 0, proj y ∈ K.D 1 ∧ ∀ p, y ∈ N.port.F p → proj y ∈ K.F p
  truncation : ∀ x ∈ L.port.D 0, ∀ y, N.pair (incl x) y =
    L.pair x (trunc (Nat.le_succ d) y)
  pull (v h h') : N.port.per (N.C.cl (N.sp (S.i v)) h') =
    incl (L.port.per (L.C.cl (L.sp v) h))
  push (w v) : S.j w = S.π v → ∀ h h',
    proj (N.port.per (N.C.cl (N.sp w) h)) = K.per (A.cl v h')

lemma Clef.plays {S : Stair T U Z} {K : Port A} {L : Shell T F} {N : Shell U G}
    (c : Clef S K L N) (r : Bud T d) (h : L.Plays r.s) (hr : r.Tuned K) :
    N.Plays (r.next S) := by
  have e (i) : N.basis (r.next S) (.inl i) = c.incl (L.basis r.s i) := c.pull _ _ _
  constructor
  · exact h.staff.extension hr c.incl c.proj c.onto c.into c.inj
      (L.port.reflects N.port _ _ c.mh c.inj) c.maps
      _ (N.mem (r.next S)) (N.mark (r.next S)) e (fun j => c.push _ _ (r.y_spec S j).2.2.2 _ _)
  intro n hn x
  have len : x ∈ length n ↔ trunc (Nat.le_succ d) x ∈ length n := by
    cases n with
    | zero => simp
    | succ n =>
      rw [mem_length_succ (by omega), mem_length_succ (by omega), trunc_trunc]
  rw [len, (L.chart r.s h).level]
  have eq (i) : L.capture r.s (trunc (Nat.le_succ d) x) i = N.capture (r.next S) x (.inl i) := by
    change L.pair _ _ = N.pair _ _
    rw [e, c.truncation _ (L.mem ..)]
  simp_rw [eq]
  refine ⟨?_, fun h i hi => h (.inl i) hi⟩
  rintro g (i|j) h
  · exact g i h
  exact False.elim (not_lt_of_ge hn h)

lemma Prelude.plays {F : Submodule ℂ (P ℂ 0 a b)} (p : Prelude T)
    (L : Shell T F)
    (x : L.port.H) (unit : L.basis p.start () = x) (ne : x ≠ 0)
    (span : ∀ y ∈ L.port.D 0, ∃ c : ℂ, c • x = y)
    (van : ∀ y ∈ L.port.D 0, y ∈ L.port.F 1 → y = 0) :
    L.Plays p.start := by
  subst x
  refine ⟨Staff.unit _ (L.mem ..) ne (L.port.ground _) span
    (fun _ l y dy hy => van y dy (L.port.anti l hy)), ?_⟩
  intro n hn
  obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
  simp

open TopologicalSpace

variable {D : Opens ℂ} {p : D → X} {fil : Flag d a}

def Flat (h : Continuous p) (q : ∀ z, Arc a (p z)) : Prop :=
  ∀ z w (r : Arc z w), (q z).trans (r.map (⟨_, h⟩ : C(↥D, X))) = q w

/-- Motion datum of total and fiber diagrams over a convex plot. -/
structure Cable (L : ∀ b, Shell T (fil b)) (hp : (domain D).Smooth M p) where
  Y : DG
  r : (domain D).dR.Pair Y Y
  assoc (u v y) : r (u*v) y = r u (r v y)
  pull : A.Hom Y
  natural (u x) : pull (T.r u x) = r ((domain D).dRPull M hp u) (pull x)
  sp (z) : Y.Hom (L (p z)).C
  square (z x) : sp z (pull x) = (L _).sp x
  scalar (z u) : (domain D).dR.Deg 0 u → ∀ y,
    sp z (r u y) = eval (domain D) z u • sp z y
  flat (q) : Flat (a:=a) hp.continuous q → ∀ y, Y.H.Deg 0 y → ∀ z w x,
    (L _).pair ((L _).port.per ((sp z).H y)) (append (q z) x) =
    (L _).pair ((L _).port.per ((sp w).H y)) (append (q w) x)

private lemma Shell.reader (L : Shell T F) (q : Arc a b) :
    ∃ g : L.C →ₗ[ℂ] Module.Dual ℂ (P ℂ d a a),
      ∀ v h x, g v x = L.pair (L.port.per (L.C.cl v h)) (append q x) := by
  let W := L.C.cycles.toSubmodule ℂ
  let f : W →ₗ[ℂ] L.port.H := L.linear.map.comp (L.C.classMap_linear ℂ).map
  obtain ⟨g, e⟩ := LinearMap.exists_extend
    ((append (a:=a) q).toLinearMap.dualMap.comp (L.pair.comp f))
  exact ⟨g, fun v h x => DFunLike.congr_fun (DFunLike.congr_fun e ⟨v, h⟩) x⟩

lemma Cable.echo {L : ∀ b, Shell T (fil b)} {hp : (domain D).Smooth M p}
    (C : Cable L hp) (s : Score T d) [DecidableEq s.I]
    {q} (hq : Flat (a:=a) hp.continuous q) :
    Echo (s.W.pull _ hp) (fun z => ((L _).capture s).comp (append (q z)).toLinearMap) := by
  have song : (s.W.pull _ hp).Song C.r (fun i => C.pull (s.e i)) := by
    refine ⟨fun i => C.pull.deg₀ (s.song.deg i), fun i => ?_⟩
    simp [Wire.pull, s.song.sing, C.natural]
  choose g e using fun z => (L _).reader (q z)
  apply song.echo C.assoc _
    (fun z => (g z).toAddMonoidHom.comp (C.sp z).toAddMonoidHom)
  · intro y dy cy z w
    refine DFunLike.ext _ _ fun x => ?_
    change g z (C.sp z y) x = g w (C.sp w y) x
    rw [e z _ ((C.sp z).cycle cy), e w _ ((C.sp w).cycle cy)]
    simpa using C.flat q hq _ (dy.cl cy) z w x
  · intro z i u du x
    change g z (C.sp z _) x = _
    rw [C.scalar z u du, C.square, map_smul, LinearMap.smul_apply, e z _ ((L _).cycle s i)]
    rfl

/-- Frame data hiding the choice of total cochain geometry. -/
structure Band (R : Scale M) (fil : Flag d a) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  tag : Tag I
  W : Wire tag M
  flag : W.Flag R
  capture (b : X) : Capture (P ℂ d a b) I
  chart (b : X) : Chart tag length (fil b) (capture b)
  echo (D' : Opens ℂ) (p' : D' → X) (hp : (domain D').Smooth M p') :
    Convex ℝ (D' : Set ℂ) → ∀ q, Flat (a:=a) hp.continuous q →
      Echo (W.pull _ hp) (fun z => (capture _).comp (append (q z)).toLinearMap)

attribute [instance] Band.fin Band.dec

lemma Score.band (s : Score T d) (L : ∀ b, Shell T (fil b)) (play : ∀ b, (L b).Plays s)
    (motion : ∀ (D : Opens ℂ) (p : D → X) (hp : (domain D).Smooth M p),
      Convex ℝ (D : Set ℂ) → Nonempty (Cable L hp)) : Nonempty (Band R fil) := by
  classical
  exact ⟨⟨s.I, s.tag, s.W, s.flag, fun b => (L b).capture s,
    fun b => (L b).chart s (play b),
    fun _ _ hp c _ hq => (motion _ _ hp c).some.echo s hq⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Flow
