module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Shows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Upgrade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.PrefixGate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Stock.Unlock

@[expose] public section
noncomputable section

/-!
Prefix capsule made by operating the spool.
Its target-sized target-tagged output remembers the slots, modulo p^(m v),
in the sense of quiet recoveries. This recovery persists to any ready descendant.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField

variable {F K A B L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
    {β : Basis K} {g : K →ₐ[ℚ] F} {C : ℕ} {R : ℝ} {v : FPlace F}
lemma exists_fplace (F : Type) [Field F] [NumberField F] [Places F]
    {p : ℕ} (hp : p.Prime) :
    ∃ v : FPlace F, v.p.val = p := by
  obtain ⟨v,hv⟩ := FPlace.below_surjective ℚ F (ratPlace ⟨p,hp⟩)
  exact ⟨v,by rw [← v.p_below ℚ,hv]; rfl⟩

/-- A signal that exhausts after reveal carries all the entropy. -/
lemma carries {X : Stock F A} {e : Axis} (r : X.Ready e) (x : A → B) (v : FPlace F)
    (recovers : ∀ {Y : Stock F A}, X.Yields e Y id →
      Y.Agree e v x → Y.Agree e v id) :
    X.entropy e.val = (X.map x).entropy e.val := by
  have h := (X.continues_adjoin _ _).yields (X.ready_residual r x)
  have fixed := recovers h ((X.also_record _ x).yields_agree h.ready.self v)
  have zero := fixed.exhaust h.ready
  rw [X.entropy_residual r x] at zero
  exact sub_eq_zero.mp zero

lemma Box.tuck (β : Basis K) {n : ℕ} (hn : 0 < n) :
    ∃ w, ∀ x, Box β x (n/4) → InCube β n (x+w) := by
  refine ⟨β.equivFun.symm (fun _ => (n : ℤ) / 2), fun x h i => ?_⟩
  have w : 4 * |β.equivFun x i| ≤ n := by
    have h' : |(β.equivFun x i : ℝ)| ≤ n/4 := h i
    exact_mod_cast (le_div_iff₀' (by norm_num)).mp h'
  change β.equivFun _ i ∈ _
  rw [map_add,LinearEquiv.apply_symm_apply,Pi.add_apply]
  have := abs_le.mp (le_refl |β.equivFun x i|)
  constructor <;> omega

variable {p s : ℕ}

/-- Ready stock with slot signals and target signal. -/
structure Coil (w : Spool C R p s) (β : Basis K) (g : K →ₐ[ℚ] F) (v : FPlace F) (L : Type) where
  A : Type
  stock : Stock F A
  ready : stock.Ready w.e
  slot : A → Fin w.m × L → 𝓞 K
  out : A → L → 𝓞 K
  inputs : Shows β g w.slot stock slot
  shows : Shows β g w.target stock out
  recover : ∀ {B : Type} {Y : Stock F B} {q : B → A}, stock.Yields w.e Y q →
    Y.Agree w.e v (slot ∘ q) → Y.Agree w.e v q
  decode : ∀ {B : Type} {Y : Stock F B} {q : B → A}, stock.Yields w.e Y q →
    (∀ l, ∀ u : Y.QuietPair w.e v,
      (p : 𝓞 K)^(w.m*w.v) ∣ out (q u.a) l - out (q u.b) l) →
    Y.Agree w.e v q

open Gates PrefixGate

namespace Spool

variable (w : Spool C R p s)

private lemma feed (h : 1000 ≤ w.N) :
    ∃ K, w.J.sub (band w.N w.m K) ∧ (band w.N 1 K).Inside w.I := by
  have mp := w.m_pos
  have mp' : (0 : ℝ) < w.m := by positivity
  have np : 0 < w.N := by linarith
  have ip := inv_pos.mpr mp'
  refine ⟨stretch (w.m : ℝ)⁻¹ w.J, ?_, ?_⟩
  · rw [Band.sub,band_a h mp,band_b h mp,stretch_a ip,stretch_b ip]
    rw [← mul_assoc, ← mul_assoc]
    constructor
    · refine mul_le_of_le_one_left w.J.pos.le ?_
      rw [← div_eq_mul_inv]
      exact (div_le_one mp').mpr (sub_le_self _ (by positivity))
    · refine le_mul_of_one_le_left w.J.pos_b.le ?_
      rw [← div_eq_mul_inv]
      exact (one_le_div mp').mpr (by simp [np.le])
  · rw [Band.Inside,band_a h Nat.one_pos,band_b h Nat.one_pos,
      stretch_a ip,stretch_b ip,Nat.cast_one]
    constructor
    · rw [mul_left_comm, lt_inv_mul_iff₀ mp']
      exact w.left
    · rw [mul_left_comm, inv_mul_lt_iff₀ mp']
      exact w.right

private lemma fits (h : 1 ≤ w.N) (hc : prefixCost + 2 ≤ C) :
    p^(w.m*w.v) * w.N^(w.m*(prefixCost+2)) ≤ w.side / 4 := by
  rw [side,Nat.cast_pow,Nat.mul_add _ w.v,pow_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm w.m, mul_comm w.m, pow_mul,pow_mul, le_div_iff₀' (by norm_num)]
  have np : 0 < w.N := by linarith
  calc
    _ ≤ (4:ℝ)^w.m * (w.N^C)^w.m := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact le_self_pow₀ (by norm_num) w.m_pos.ne'
      · gcongr
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) w.width _

/-- Coil from slot packet. -/
theorem coil [Finite L] (hc : prefixCost + 2 ≤ C)
    (gr : Grain β R) (hv : v.p.val = p)
    {X : Stock F (L → 𝓞 K)} (hx : Fits β g w.slot X) :
    ∃ c : Coil w β g v L,
      c.stock.height ≤ w.m * X.height ∧
      w.m * X.entropy w.e.val ≤ c.stock.entropy w.e.val + size L * (w.m/w.N) := by
  let := Fintype.ofFinite L
  let U := Stock.pi (fun _ : Fin w.m => X)
  let T := U.promote w.e
  have cont (i : Fin w.m) : X.Continues w.e (T.map fun a => a i) :=
    (Stock.continues_pi (fun _ => X) i w.e).trans ((U.continues_promote _).map _)
  have inputs : Shows β g w.slot T (fun a (il : Fin w.m × L) => a il.1 il.2) :=
    Shows.stack (fun i => hx.shows.pull (cont i))
  have large : 1000 ≤ w.N := by linarith [w.base,Real.one_le_exp gr.pos.le]
  obtain ⟨K',cover,feed⟩ := w.feed large
  have paid : prefixCost ≤ w.N :=
    (Nat.cast_le.mpr (by omega : prefixCost ≤ C)).trans w.cost
  have r : T.Ready w.e := U.ready_promote _
  obtain ⟨B,Y,f,y,up,box,tag,val⟩ :=
    Stock.unlock (x := fun l i (a : Fin w.m → L → 𝓞 K) => a i l) r gr w.prime w.power hv w.base paid w.ternary
      (fun l i _ ha => inputs.cube _ ha (i,l)) cover feed (fun l i => inputs.tag (i,l))
  obtain ⟨z,hz⟩ := Box.tuck β w.side_pos
  refine ⟨{
    A := B
    stock := Y
    ready := up.ready
    slot a il := f a il.1 il.2
    out a l := y l a + z
    inputs := inputs.pull up.cont
    shows := {
      free := fun _ h => (Finset.notMem_empty _ h).elim
      cube a _ l := hz _ ((box l a).mono (w.fits (by linarith) hc))
      tag l := (tag l).add (.const z)
    }
    recover := ?_
    decode := ?_
  }, ?_, ?_⟩
  · intro D Z q k h
    apply up.recover k
    intro u
    exact funext fun i => funext fun l => congrFun (h u) (i,l)
  · intro D Z q k h
    apply up.recover k
    intro u
    funext i l
    exact val k l (fun u => by simpa using h l u) i u
  · apply up.height.trans
    apply (U.height_promote _).trans
    simpa using Stock.height_pi (fun _ : Fin w.m => X)
  · rw [size_card]
    have step := up.entropy
    have eq : T.entropy w.e.val = w.m * X.entropy w.e.val := by
      simp [T,U,Stock.entropy_promote,Stock.entropy_pi]
    exact eq.symm.trans_le step

theorem raise (hc : prefixCost + 2 ≤ C) (gr : Grain β R) {q}
    (hq : Possible β g w.slot q) :
    ∃ t, Possible β g w.target t ∧
      t.h ≤ w.m * q.h ∧ w.m * q.E - w.m/w.N ≤ t.E := by
  obtain ⟨slot,hx,rfl⟩ := hq
  obtain ⟨v,hv⟩ := exists_fplace F (PrimeChoice.prime w.prime)
  obtain ⟨c,hc,ec⟩ := w.coil hc gr hv hx
  obtain ⟨t,ht,eq,hh⟩ := c.shows.possible
  have all := carries c.ready c.out v (fun via asc => c.decode via (fun l u => by
    have e : c.out u.a l = c.out u.b l := congrFun (asc u) l
    simp [e]))
  change _ = (c.stock.map _).entropy w.e.val at eq
  rw [← all] at eq
  refine ⟨t,ht,le_of_mul_le_mul_left ?_ (size_pos slot.Lane),
    le_of_mul_le_mul_left ?_ (size_pos slot.Lane)⟩
  · rw [mul_left_comm (size _),size_mul_h]
    exact hh.trans hc
  · rw [mul_sub,mul_left_comm,size_mul_E,eq, sub_le_iff_le_add]
    exact ec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spool
