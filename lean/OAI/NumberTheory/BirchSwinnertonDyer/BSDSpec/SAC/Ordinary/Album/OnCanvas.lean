module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACSensors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pencil.Encode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Ordinary.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CanvasBox
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps

/-! At canonical splitting bases: comparison of literal length prescriptions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Ordinary

namespace Album
open Filter Topology Classical

variable (M : Album) {I : Type} (s : I → Slot)

abbrev models := fun i => (M.page (s i)).model
abbrev apertures := fun i => (s i).a
abbrev split : Bases s := fun i => (M.page (s i)).splitting

def see : Marker s → P2.Marker (M.models s)
  | .inl d => .pin (poles d.val)
  | .inr ⟨i,x⟩ => .jet i (M.mark (s i) x)

abbrev send (e : Expr (Marker s)) := e.term.rename (M.see s)

open P2.Canvas

abbrev power (n : ℕ) (i) := ⌊(s i).a * n.factorial / (s i).P.deg⌋₊

lemma power_eq (n i) :
    degrees (M.models s) (apertures s) n i = power s n i := by
  unfold degrees models apertures P2.Pencil.power power
  rw [Pencil.Encoding.degree]


def factorE (i) {d d'} (h : d = d') : (M.models s i).HMon d ≃ (M.split s i).Mon d' :=
  h ▸ (M.page (s i)).equiv d

lemma taylor (i) {d d'} (h : d = d') (x r) (a : (M.split s i).Mon d' → Qbar) :
    ((M.models s i).taylor (M.mark (s i) x) d r).mulVec (a ∘ M.factorE s i h) = 0 ↔
      (s i).P.Vanishes (M.split s i) x r a := by
  subst d'
  exact (Pencil.Encoding.taylor_iff (M.page (s i)) ..).symm

def frameE (n : ℕ) :
    Box (M.models s) (apertures s) n ≃ Ordinary.Frame s (M.split s) n :=
  Equiv.piCongrRight (fun i => M.factorE s i (M.power_eq s n i))

open P2.Count

variable {L : ℕ → Type}

def write :
    Ordinary.Lists (M.split s) L ≃+ P2.Count.Lists L (Box (M.models s) (apertures s)) where
  toFun a n k := a n k ∘ M.frameE s n
  map_add' _ _ := rfl
  invFun b n k := b n k ∘ (M.frameE s n).symm
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp


lemma vanish (a : Ordinary.Lists (M.split s) L) (i x n r k) :
    Vanish _ _ i (M.mark (s i) x) r (M.write s a n k) ↔
    ∀ m, (s i).P.Vanishes (M.split s i) x r
      (fun g => a n k (Function.update m i g)) := by
  refine Iff.trans ?_ ((M.frameE s n).surjective.forall).symm
  refine forall_congr' fun m => ?_
  rw [← M.taylor s i (M.power_eq s n i)]
  have he : (fun g => M.write s a n k (Function.update m i g)) =
      (fun g => a n k (Function.update (M.frameE s n m) i g)) ∘
        M.factorE s i (M.power_eq s n i) := by
    refine funext fun g => congrArg (a n k) (funext fun j => ?_)
    rcases eq_or_ne j i with rfl|ne
    · simp [frameE]
    · simp [frameE,ne]
  rw [he]

section
variable [Fintype I]

abbrev canvas (u : P2.Factorial) (E : P2.Level) : P2.Canvas :=
  ⟨u,E,volume (apertures s), volume_pos fun i => (s i).pos⟩

abbrev scale (u : P2.Factorial) (E : P2.Level) :=
  (canvas s u E).scale I

variable (u : P2.Factorial) (E : P2.Level)

lemma bounded (a : Ordinary.Lists (M.split s) L) (p) :
    BB (scale s u E) E (poles p) (M.write s a) ↔
      BoundedAt u.u (work E) (M.split s) p a := by
  rw [bounded_iff u (Nat.card I) (E.degree * (canvas s u E).c)]
  constructor
  · intro h
    rw [← (M.write s).symm_apply_apply a]
    exact Bound.reindex h (fun n (x : L n × _) => (x.1,(M.frameE s n).symm x.2))
  · intro h
    exact Bound.reindex h (fun n (x : L n × _) => (x.1,M.frameE s n x.2))


lemma slow :
    Slow (scale s u E) (fun n => Nat.card (Ordinary.Frame s (M.split s) n)) := by
  simp_rw [← Nat.card_congr (M.frameE s _), Nat.card_eq_fintype_card]
  exact ((canvas s u E).coords (M.models s) (apertures s)).slow

abbrev denom (E : P2.Level) (n : ℕ) : ℝ :=
  n.factorial * (Nat.card (Ordinary.Frame s (M.split s) n) : ℝ) * E.degree

lemma ratio :
    Tendsto (fun n => M.denom s E n / (scale s u E).s n) u.f (𝓝 1) := by
  have h := ((canvas s u E).normalized_tendsto I (tendsto_card_box
    (M.models s) (apertures s) u)).mul_const (E.degree : ℝ)
  have hv : 0 < volume (apertures s) := (canvas s u E).c_pos
  have hd : 0 < (E.degree : ℝ) := by exact_mod_cast E.degree_pos
  have he : volume (apertures s) / (E.degree * volume (apertures s)) * E.degree = 1 := by
    field_simp
  rw [posPart_of_nonneg (fun i => (s i).pos.le)] at h
  rw [← he]
  refine h.congr fun n => ?_
  rw [denom, ← Nat.card_congr (M.frameE s n), Nat.card_eq_fintype_card,
    mul_div_right_comm _ (E.degree : ℝ)]
  rfl


lemma cost_write (a : Ordinary.Lists (M.split s) L) :
    cost (scale s u E) (M.write s a) = rate u.u (work E) (M.split s) a := by
  have tt := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (M.ratio s u E)) (by simp)
    (tendsto_rate u.u (work E) a) (by simp)
  rw [ENNReal.ofReal_one, one_mul] at tt
  refine tendsto_nhds_unique (P2.Count.tendsto_rate _ _) (tt.congr' ?_)
  filter_upwards [(M.ratio s u E).eventually_const_lt zero_lt_one] with n hn
  have he : (Set.range (M.write s a n)).ncard = count a n := by
    let f := Equiv.arrowCongr (M.frameE s n).symm (Equiv.refl Qbar)
    change (Set.range (f ∘ a n)).ncard = _
    rw [Set.range_comp,Set.ncard_image_of_injective _ f.injective]; rfl
  rw [bp, ← ENNReal.ofReal_mul hn.le,he]
  congr 1
  have hd : 0 < M.denom s E n :=
    (div_pos_iff_of_pos_right ((scale s u E).s_pos n)).mp hn
  change _ * (_ / M.denom s E n) = _
  rw [div_mul_div_comm,mul_comm _ (M.denom s E n),mul_div_mul_left _ _ hd.ne']


omit [Fintype I] in
lemma valid (d : Direction) : (poles d.val).IsPin ∧ 0 < poles d.val := by
  have h := d.prop
  refine ⟨(poles_pin _).mpr h.1,?_⟩
  rw [lt_iff_le_not_ge,poles_nonneg]
  exact ⟨h.2.le,mt ((poles_le d.val 0).mp) (not_le_of_gt h.2)⟩

lemma level {L : Index} (p : Pole) (e : Expr (Marker s)) (t : ℝ)
    (a : Ordinary.Lists (M.split s) L) :
    (canvas s u E).level _ _ (poles p) L (M.send s e) t (M.write s a) ↔
      weak u.u (work E) (M.split s) p e t a := by
  induction e generalizing a t with
  | atom m =>
    rw [show M.send s (.atom m) = .atom (M.see s m) from rfl,P2.Canvas.level]
    rcases m with d|⟨i,x⟩
    · rw [see]
      rw [leaf, _root_.ite_eq_left (valid _), weak,(M.write s).surjective.exists]
      refine exists_congr fun b => ?_
      rw [← map_sub,← map_smul, ← map_sub]
      exact and_congr (by rw [M.cost_write]) (M.bounded ..)
    · rw [see]
      rw [leaf, weak,(M.write s).surjective.exists]
      refine exists_congr fun b => ?_
      rw [← map_sub]
      refine and_congr (by rw [M.cost_write]) (and_congr (M.bounded ..) ?_)
      simp_rw [M.vanish]
      rfl
  | const c =>
    rw [show M.send s (.const c) = .const c from rfl,P2.Canvas.level,weak]
    exact or_congr Iff.rfl (by rw [M.cost_write])
  | shift e c ih =>
    rw [show M.send s (.shift e c) = .shift (M.send s e) c from rfl,P2.Canvas.level,weak,ih]
  | scale e c hc ih =>
    change (canvas s u E).level _ _ _ _ (.scale (M.send s e) c) _ _ ↔ _
    rw [P2.Canvas.level,_root_.ite_eq_left hc,weak,ih]
  | inf e f ih jh =>
    rw [show M.send s (.inf e f) = .inf (M.send s e) (M.send s f) from rfl,
      P2.Canvas.level,weak,ih,jh]
  | add e f ih jh =>
    change (canvas s u E).level _ _ _ _ (.add (M.send s e) (M.send s f)) _ _ ↔ _
    rw [P2.Canvas.level,weak]
    refine forall_congr' fun r => forall_congr' fun s' => imp_congr_right fun _ => ?_
    rw [(M.write s).surjective.exists]
    refine exists_congr fun b => ?_
    rw [(M.write s).surjective.exists]
    refine exists_congr fun c => ?_
    rw [ih,jh,← map_add, ← map_sub]
    exact and_congr (by rw [M.cost_write]) (and_congr (M.bounded ..) (and_congr (M.bounded ..) Iff.rfl))


end
end Album
end Ordinary
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
