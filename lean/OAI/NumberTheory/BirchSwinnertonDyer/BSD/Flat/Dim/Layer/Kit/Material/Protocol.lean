module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit.Path

/-!
## Path guarantees

These are three views of the same wire network. See `Path` for definitions.

* **Accuracy** — cut tile directions and leave both ends open as
  independent words. Feed them into path demand ports, shifting since
  path width covers tile width. With ideal wires there this reconnects
  the tiles exactly. Then substitute the path palette.
* **Pricing** — collapse to one column. Direction cables are cut,
  so pay only the ordinary links; separate the cost into Euclidean and
  traffic, and use both motifs' price bounds.
* **Hardware** — each endpoint can locally evaluate, given incoming
  payload.
-/

set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
noncomputable section
open Motif BSD.H
open Fintype (card)

variable {s : Kit}

namespace Material

variable (m : s.Material)

/-! ## Accuracy -/

theorem ideal_eq (s : Kit) (x) :
    s.ideal x = test (s.SameCat true x) * wires s.m₁ (s.tilePins x) := by
  rw [ideal,wires,← test_and,Bool.forall_bool,Sum.forall]
  have cat : (∀ c, Tied (s.m₁ (.inl c)) (s.tilePins x (.inl c))) ↔ s.SameCat false x :=
    s.cat_ties false x
  have dat (i) : Tied (s.m₁ (.inr i)) (s.tilePins x (.inr i)) ↔ s.DataOk x :=
    s.tied_data (fun b ↦ (x b).1)
  rw [cat]
  simp only [dat, forall_const]
  ac_rfl

theorem first :
    Accurate s.D s.A s.p (s.B^1010)
      s.ideal (fun x ↦ ∑ l, (m.one l).stamp.term * sc (m.stem l x)) := by
  have h := (m.accurate₁.pre s.tilePins).mul_dig
    (fun x ↦ test (s.SameCat true x)) (fun _ ↦ test_dig _)
  refine h.congr (fun _ ↦ (ideal_eq ..).symm) (fun x ↦ ?_)
  rw [palette, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [stem,map_mul,mul_left_comm]

abbrev Early (s : Kit) := s.Phase → s.Early
abbrev Shared (s : Kit) := s.Phase → Supply₁ s.k → s.Word

/-- Tie direction ends together. -/
def close (v : Shared s) : Early s := fun j ↦ fun
  | .inl i => v j i
  | .inr d => v j (.inr d)

theorem close_inj : Function.Injective (close (s := s)) :=
  fun _ _ h ↦ funext fun j ↦ funext fun i ↦ congrFun (congrFun h j) (.inl i)

theorem cut_close (v : Shared s) (j) :
    s.cut (close v j) = both (v j) := by
  funext i b
  cases i <;> cases b <;> rfl

def weight (μ : s.Labels) (x : s.Boundary) (u : Early s) :=
  ∏ j, (m.one (μ j)).run (s.tilePins (x j)) (s.cut (u j))

def ties (c μ x u) :=
  ∀ i, Tied (s.m₂ c i) (m.pathPins c μ x u i)

theorem tied_closed {c μ x u} (h : m.ties c μ x u) :
    u ∈ Set.range close := by
  refine ⟨fun j i ↦ u j (.inl i), ?_⟩
  funext j w
  rcases w with i|d
  · rfl
  exact shift_injective ((m.one (μ j)).mask (.inr d)) (s.m₂ c (j,.inr d))
    (h (j,.inr d)).1

theorem ties_closed {c μ x} {v : Shared s} (fit : m.FitsPath c μ)
    (nz : m.weight μ x (close v) ≠ 0) :
    m.ties c μ x (close v) ↔ ∀ j, s.SameCat true (x j) := by
  constructor
  · intro h j
    exact (s.cat_ties true (x j)).mp fun i ↦ h (j,.inl i)
  · rintro good ⟨j,i|d⟩
    · exact (s.cat_ties true (x j)).mpr (good j) i
    · have k : (m.one (μ j)).run (s.tilePins (x j)) (s.cut (close v j)) ≠ 0 :=
        fun z ↦ nz (Finset.prod_eq_zero (Finset.mem_univ j) z)
      exact ⟨rfl, ((m.one _).canonical_run k (.inr d)).shift
        (m.cover (μ j) c (fit j) j d)⟩

theorem reconnect {c μ} (fit : m.FitsPath c μ) (x) :
    ∑ u, m.weight μ x u * wires (s.m₂ c) (m.pathPins c μ x u) =
    ∏ j, m.stem (μ j) (x j) := by
  unfold stem Panel.eval
  rw [Finset.prod_mul_distrib, Fintype.prod_sum, Finset.mul_sum, ← test_all]
  symm
  refine Fintype.sum_of_injective close close_inj _ _ ?_ ?_
  · intro u hu
    have h : ¬ m.ties c μ x u := fun h ↦ hu (m.tied_closed h)
    exact mul_eq_zero_of_right _ (test_neg h)
  · intro v
    have eq : m.weight μ x (close v) =
        ∏ j, (m.one (μ j)).run (s.tilePins (x j)) (both (v j)) := by
      simp [weight,cut_close]
    rw [← eq, mul_comm]
    change _ = _ * test (m.ties ..)
    by_cases z : m.weight μ x (close v) = 0
    · simp [z]
    · rw [m.ties_closed fit z]

abbrev Later (s : Kit) := Supply₂ s.k s.F.L → s.Word

def unpack (s : Kit) : s.State ≃ Early s × Later s where
  toFun z := (s.early z, s.other z)
  invFun v j
    | .inl i => v.1 j i
    | .inr i => v.2 (j,i)
  left_inv _ := by funext j i; cases i <;> rfl
  right_inv _ := rfl

theorem replace (c μ ν x) :
    m.kernel c μ ν x =
    ∑ u, m.weight μ x u * (m.two c ν).eval (m.pathPins c μ x u) := by
  unfold kernel run node Panel.eval
  simp_rw [Finset.prod_mul_distrib, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (unpack s) _ _ fun z ↦ ?_
  rw [Panel.run, Fintype.prod_prod_type]
  rfl

theorem palette_sum (c μ x) :
    ∑ u, sc (m.weight μ x u) * palette (m.two c) (m.pathPins c μ x u) =
    ∑ ν, (m.two c ν).stamp.term * sc (m.kernel c μ ν x) := by
  simp_rw [palette, replace, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem batches : m.Batches := by
  refine ⟨m.first, ?_⟩
  have h := m.accurate₂.mono (show s.p ≤ s.F.L*s.p from by kit_bounds s) le_rfl
  refine (h.contract (b := 0) (c := s.B^20)
    (fun (t : m.Item) u ↦ (t.c, m.pathPins t.c t.μ t.x u))
    (fun t u ↦ m.weight t.μ t.x u) ?_ ?_ ?_).congr
      (fun t ↦ m.reconnect t.fits t.x) (fun _ ↦ m.palette_sum ..)
  · intro t u
    rw [zero_mul]
    exact Tame.dig (Dig.prod fun _ ↦ (m.one _).dig_run ..)
  · exact card_thin ((thinArr s.Phase s.earlyThin).mono (by lane_cost s))
  · rw [zero_mul,add_zero,two_mul]
    exact Nat.add_le_add_left (by kit_bounds s (unfold := [late])) _

/-! ## Pricing -/

theorem pay_links {P D S E I A : Type} {k : ℕ}
    [Fintype P] [Fintype E] [Fintype I] [Finite A]
    {dem : D → Bool → P} {sup : S → Bool → P}
    (f : Format (Plane k) A) (pos : P → Plane k)
    (a : Panel I dem sup)
    (paid : E → S) (x : A → Ports I D) (y : A → Ports I S)
    (dx : ∀ d b, f.Local (pos (dem d b)) (fun u ↦ x u d b))
    (src : ∀ j, f.Local (pos (sup j false)) (fun u ↦ y u j false))
    (recv : ∀ j, f.Local (pos (sup j true)) (fun u ↦ y u j true) ∨
        (j ∈ Set.range paid ∧ ∀ u, y u j true = y u j false)) :
    Cheap f
      (∑ e, a.width (paid e) * euclid (pos (sup (paid e) false)) (pos (sup (paid e) true)))
      (fun u ↦ a.run (x u) (y u)) := by
  classical
  refine Cheap.network pos (fun p u ↦ a.gate p (x u) (y u)) _ _ _
    (fun e u (i : {i // a.mask (paid e) i}) ↦ y u (paid e) false i) ?_ ?_ ?_
  · simp [Panel.width,card_active]
  · intro e u v h
    exact funext fun i ↦ congrFun (src (paid e) h) i.val
  · intro p u v h msg
    refine a.loc ?_ ?_ ?_
    · rintro d b rfl; exact dx d b h
    · rintro j rfl; exact src j h
    rintro j rfl
    rcases recv j with r | ⟨⟨e,rfl⟩,r⟩
    · exact congrArg (restrict _) (r h)
    · rw [r,r]
      funext i
      unfold restrict
      cases hi : a.mask (paid e) i
      · simp
      exact congrArg (true && ·) (congrFun (msg e rfl) ⟨i,hi⟩)

abbrev Whole (s : Kit) := s.Boundary × s.State

def pos (s : Kit) (p : Party₁ s.k) := s.F.pos p.2

/-- Collapsed format: state words also live at their owner levels. -/
def fmt (s : Kit) : Format (Plane s.k) (Whole s) :=
  s.boundaryFmt.prod (Format.pi fun _ ↦ Format.legs fun i ↦ pos s (s.owner i))

theorem owned (s : Kit) (j i) :
    (fmt s).Local (pos s (s.owner i)) (fun u ↦ u.2 j i) :=
  fun _ _ h ↦
    Format.legs_agrees.mp (Format.pi_agrees.mp (Format.prod_agrees.mp h).2 j) i rfl

theorem endpoint (j b) {u v : Whole s} {p} (h : (fmt s).agrees p u v) :
    s.endpointFmt.agrees p (u.1 j b) (v.1 j b) :=
  (s.boundaryFmt_agrees ..).mp (Format.prod_agrees.mp h).1 j b

theorem catalyst (s : Kit) (j h i b) :
    (fmt s).Local (pos s (catLoc i b)) (fun u ↦ s.catPort h (u.1 j) i b) :=
  fun _ _ a ↦ congrArg s.putCat
    (((s.endpointFmt_agrees ..).mp (endpoint j i.1 a)).2 h i.2 b (by
      rw [s.radius]
      rfl))

def fee₁ (l) := ∑ e, (m.one l).width (.inl e) * s.F.length₁ e
def fee₂ (c ν) := ∑ e, (m.two c ν).width e * s.F.length₂ e

theorem cheap₁ (j l) :
    Cheap (fmt s) (m.fee₁ l) (fun u ↦
      (m.one l).run (s.tilePins (u.1 j)) (s.cut (s.early u.2 j))) := by
  refine pay_links (fmt s) (pos s) (m.one l) Sum.inl _ _ ?_ ?_ ?_
  · rintro (i|_) b
    · exact catalyst s j false i b
    intro u v h
    exact congrArg s.putData (((s.endpointFmt_agrees ..).mp (endpoint j b h)).1 rfl)
  · rintro (e|d)
    · exact owned s j (.inl (.inl (.inl e)))
    · exact owned s j (.inl (.inl (.inr d)))
  · rintro (e|d)
    · exact .inr ⟨⟨_,rfl⟩,fun _ ↦ rfl⟩
    · exact .inl (owned s j (.inl (.inr d)))

theorem cheap₂ (c μ ν) :
    Cheap (fmt s) (m.fee₂ c ν) (fun u ↦
      (m.two c ν).run (m.pathPins c μ u.1 (s.early u.2)) (both (s.other u.2))) := by
  refine pay_links (fmt s) (fun p : Party₂ s.k s.F.L ↦ pos s p.2) (m.two c ν) (id : Supply₂ _ _ → _)
    (fun u ↦ m.pathPins c μ u.1 (s.early u.2)) (fun u ↦ both (s.other u.2)) ?_ ?_ ?_
  · rintro ⟨j,i | d⟩ b
    · exact catalyst s j true i b
    intro u v h
    exact congrArg (m.carry c j (μ j) d)
      (owned s j (.inl (s.dirIndex d b)) (by rw [s.owner_dir]; exact h))
  · intro i
    rw [s.owner_second]
    exact owned s i.1 (.inr i.2)
  · exact fun i ↦ .inr ⟨⟨_,rfl⟩,fun _ ↦ rfl⟩

theorem cheap (c μ ν) :
    Cheap s.boundaryFmt ((∑ j, m.fee₁ (μ j)) + m.fee₂ c ν) (m.kernel c μ ν) := by
  have h := (Cheap.prod fun j ↦ m.cheap₁ j (μ j)).mul (m.cheap₂ c μ ν)
  have h' : Cheap (fmt s) _ (fun u ↦ m.run c μ ν u.1 u.2) := h.congr (fun u ↦ by
    simp [run,node,Panel.run,Finset.prod_mul_distrib,Fintype.prod_prod_type])
  exact h'.hide

def tile₁ (l) := ∑ x, (m.one l).width (.inl (.inr x))
def tile₂ (c ν j) := ∑ x, (m.two c ν).width (j,.inl (.inr x))

theorem traffic_eq (c μ ν) :
    m.traffic c μ ν =
      (∑ j, m.tile₁ (μ j)) + (∑ j, m.tile₂ c ν j) + pop (m.joinMask c ν s.last) := by
  rw [traffic, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pop_prod,Fintype.sum_bool,add_comm,pop_prod,pop_prod]
  rfl

theorem cost₁_eq (l) :
    s.F.cost₁ (m.one l).width = m.fee₁ l + m.tile₁ l := by
  simp_rw [Frame.cost₁,mul_add,Finset.sum_add_distrib]
  refine congrArg (m.fee₁ l + ·) ?_
  rw [Fintype.sum_sum_type]
  simp [dynamic,tile₁]

theorem cost₂_eq (c ν) :
    s.F.cost₂ (m.two c ν).width =
      m.fee₂ c ν + ((∑ j, m.tile₂ c ν j) + pop (m.joinMask c ν s.last)) := by
  simp_rw [Frame.cost₂,mul_add,Finset.sum_add_distrib]
  refine congrArg (m.fee₂ c ν + ·) ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type, dynamic₂]
  rw [Finset.sum_add_distrib]
  simp [tile₂,dynamic]
  rw [pop_prod, Nat.cast_sum]
  rfl

theorem basePrice (s : Kit) :
    s.F.b₁ * s.p + s.F.b₂ * s.p ≤ 8*s.k*s.M*s.r*s.p + (s.v : ℝ) := by
  rw [← add_mul, s.radius,s.copies_eq]
  refine (mul_le_mul_of_nonneg_right s.combined (Nat.cast_nonneg _)).trans ?_
  have h : (s.H : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt s.Hpos
  rw [add_mul,s.p_eq,Nat.cast_mul,one_div,inv_mul_cancel_left₀ h]

theorem fee_bound (c μ ν) :
    (∑ j, m.fee₁ (μ j)) + m.fee₂ c ν ≤ m.cost c μ ν := by
  have t := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ m.price₁ (μ j)
  have p := m.price₂ c ν
  simp_rw [m.cost₁_eq,Finset.sum_add_distrib] at t
  rw [← Finset.mul_sum] at t
  simp only [Phase,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  rw [m.cost₂_eq] at p
  have g := mul_le_mul_of_nonneg_left (basePrice s) (Nat.cast_nonneg s.F.L)
  have b : (s.F.C : ℝ) ≤ s.B := Nat.cast_le.mpr s.C_le
  have e : (if c = none then (s.F.C : ℝ)*s.p else 0) ≤
      if c = none then (s.B : ℝ)*s.p else 0 := by
    split
    · exact mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)
    · exact le_rfl
  rw [cost,m.traffic_eq]
  push_cast at p ⊢
  rw [← Finset.mul_sum] at t
  have z := mul_le_mul_of_nonneg_right b
    (show 0 ≤ (∑ j, ((m.one (μ j)).stamp.charge : ℝ)) + (m.two c ν).stamp.charge from
      add_nonneg (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  linarith only [t,p,g,z,e]

theorem priced : m.Priced :=
  fun c μ ν ↦ (m.cheap c μ ν).mono (m.fee_bound c μ ν)

/-! ## Hardware -/

variable {Ω : Type} {Γ : Info Ω}

/-- Compute at one node by availability of local ports.
Demand ports may need paid preprocessing.
Supply receivers only need masked data. -/
theorem payGate {P D S I : Type} [Fintype D]
    {dem : D → Bool → P} {sup : S → Bool → P}
    {a : Ω → Panel I dem sup} {bill : ℕ}
    (prog : ∀ Δ : Info Ω, Δ.Extends Γ → Computes Δ a bill)
    (n : ℕ) (p : P)
    (x : Ω → Ports I D) (y : Ω → Ports I S)
    (dx : ∀ d b, dem d b = p → Pay Γ n (fun ω ↦ x ω d b))
    (src : ∀ j, sup j false = p → Pay Γ 0 (fun ω ↦ y ω j false))
    (recv : ∀ j, sup j true = p →
      Pay Γ 0 (fun ω ↦ y ω j true) ∨
      Pay Γ 0 (fun ω ↦ restrict ((a ω).mask j) (y ω j true))) :
    Pay Γ (card D * (2*n) + bill)
      (fun ω ↦ signBits ((a ω).gate p (x ω) (y ω))) := by
  classical
  let req ω d b := if dem d b = p then x ω d b else default
  have need : Pay Γ (card D * (2*n)) req := by
    rw [← Fintype.card_bool]
    refine Pay.pi fun d ↦ Pay.pi fun b ↦ ?_
    by_cases e : dem d b = p
    · simpa [req,e] using dx d b e
    · simp only [req,e,↓reduceIte]
      exact (Pay.const _).mono (Nat.zero_le _)
  have target j : ∃ v, Pay Γ 0 v ∧ ∀ ω, sup j true = p →
      restrict ((a ω).mask j) (v ω) = restrict ((a ω).mask j) (y ω j true) := by
    by_cases e : sup j true = p
    swap; · exact ⟨_,Pay.const default,fun _ h ↦ (e h).elim⟩
    rcases recv j e with h|h
    · exact ⟨_,h,fun _ _ ↦ rfl⟩
    · exact ⟨_,h,fun _ _ ↦ restrict_eq_iff.mpr (canon_restrict _ _)⟩
  choose v paid good using target
  let resp : Ω → Ports I S := fun ω j ↦ fun
    | false => if sup j false = p then y ω j false else default
    | true => v j ω
  have read : Pay Γ 0 resp := by
    refine .all fun j ↦ .all ?_
    rintro (_|_)
    · by_cases e : sup j false = p
      · simpa [resp,e] using src j e
      · simp only [resp,e,↓reduceIte]
        exact Pay.const _
    · exact paid j
  refine need.bind fun Δ ext got ↦
    ((prog Δ ext).gate p got (read.extend ext)).congr fun ω ↦
      congrArg signBits ((a ω).loc (fun d b h ↦ _root_.ite_eq_left h) (fun j h ↦ _root_.ite_eq_left h) (fun j ↦ good j ω))

theorem payCarry {c : Ω → s.Color} {l : Ω → s.Label}
    (hc : Pay Γ 0 c) (hl : Pay Γ 0 l) (j d)
    {w : Ω → s.Word} (hw : Pay Γ 0 w) :
    Pay Γ (s.n^60*s.p) (fun ω ↦ m.carry (c ω) j (l ω) d (w ω)) := by
  refine (((m.compute₁ hl).mask.app (.inr d)).shift
    (hc.lut (fun c ↦ s.m₂ c (j,.inr d)) s.thinColor s.thinWord) hw
    (Thin.bool.mono (show 1 ≤ s.low from by kit_bounds s))
    (by lane_cost s)).mono ?_
  lane_cost s (unfold := [routeCost])

theorem catPay {b} {x : Ω → s.Pair}
    (pins : Pay Γ 0 (fun ω ↦ x ω b))
    (h i r) (e : i.1 = b) :
    Pay Γ 0 (fun ω ↦ s.catPort h (x ω) i r) := by
  subst b
  exact (((pins.snd.app h).app i.2).app r).map s.wiredCat

theorem hardware : m.Hardware := by
  constructor
  · intro Ω Γ j c l ν hc hl hν
    apply Pay.start
    buy a := (m.compute₁ hl).mask
    buy b := (m.compute₂ hc hν).mask
    refine .finish (.all ?_) (by omega)
    rintro ⟨_|_,x,i⟩
    · exact (a.app (.inl (.inr x))).app i
    · exact (b.app (j,.inl (.inr x))).app i
  · intro Ω Γ j c ν hc hν
    apply Pay.start
    buy b := (m.compute₂ hc hν).mask
    exact .finish (.all fun t ↦ (b.app (j,.inr t.1)).app t.2) (by omega)
  intro Ω Γ j b t c μ ν x z hc hl hν pins own recv prev
  refine Pay.mono (Pay.mulSign
    (payGate (fun Δ e ↦ m.compute₁ (hl.extend e)) 0 (b,t)
      (fun ω ↦ s.tilePins (x ω j))
      (fun ω ↦ s.cut (s.early (z ω) j)) ?_ ?_ ?_)
    (payGate (fun Δ e ↦ m.compute₂ (hc.extend e) (hν.extend e))
      (s.n^60*s.p) (j,b,t)
      (fun ω ↦ m.pathPins (c ω) (μ ω) (x ω) (s.early (z ω)))
      (fun ω ↦ both (s.other (z ω))) ?_ ?_ ?_)) (by lane_cost s)
  · rintro (i|_) r e
    · exact catPay pins false i r (congrArg Prod.fst e)
    have er : r = b := congrArg Prod.fst e
    subst r
    exact pins.fst.map s.wiredData
  · rintro (e|d) h
    · exact own (.inl (.inl (.inl e))) (congrArg Prod.fst h)
    · exact own (.inl (.inl (.inr d))) (congrArg Prod.fst h)
  · rintro ((⟨a,y,w⟩ | y) | d) h
    · exact .inl (own (.inl (.inl (.inl (.inl (a,y,w))))) (congrArg Prod.fst h))
    · exact .inr (.all fun i ↦ (recv (congrArg Prod.fst h.symm)).app (false,y,i))
    · exact .inl (own (.inl (.inr d)) (congrArg Prod.fst h))
  · rintro ⟨k,i|d⟩ r e
    · have ek : k = j := congrArg Prod.fst e
      subst k
      exact (catPay pins true i r (congrArg (fun p ↦ p.2.1) e)).mono (Nat.zero_le _)
    · have ek : k = j := congrArg Prod.fst e
      subst k
      exact m.payCarry hc hl j d (own (.inl (s.dirIndex d r))
        (by rw [s.owner_dir]; exact congrArg (fun p ↦ p.2.1) e))
  · rintro ⟨k,i⟩ e
    rw [s.owner_second] at e
    have ek : k = j := congrArg Prod.fst e
    subst k
    exact own (.inr i) (congrArg (fun p ↦ p.2.1) e)
  · rintro ⟨k,w|y⟩ e
    · have ek : k = j := congrArg Prod.fst e
      subst k
      rcases w with ⟨a,y,w⟩ | y
      · exact .inl (own (.inr (.inl (.inl (a,y,w)))) (congrArg (fun p ↦ p.2.1) e))
      exact .inr (.all fun i ↦
        (recv (congrArg (fun p ↦ p.2.1) e.symm)).app (true,y,i))
    · have ek : k = j-1 := eq_sub_of_add_eq (congrArg Prod.fst e)
      subst k
      exact .inr (.all fun i ↦ (prev (congrArg (fun p ↦ p.2.1) e.symm)).app (y,i))

end Material
end

public theorem Material.pathResults {s : Kit} (m : s.Material) :
    m.Batches ∧ m.Priced ∧ m.Hardware :=
  ⟨m.batches,m.priced,m.hardware⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
