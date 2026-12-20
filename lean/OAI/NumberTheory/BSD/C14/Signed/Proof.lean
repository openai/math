module

public import OAI.NumberTheory.BSD.C14.Signed.Spec
import OAI.NumberTheory.BSD.C14.Signed.Movement
import OAI.NumberTheory.BSD.C14.Cost.PurseAPI

/-!
# Signed difference from collision
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C14.Signed
open ShaFiniteness HeckeWeil.AR

universe v
variable {σ : Type v} {B : Bank σ} {p : Param}

/-! ## More purse lemmas -/

section
variable {ι : Type} [Fintype ι] {q : Purse B}
  {b : Blocks B.L ι} {Z S T : Finset (Addr σ)}
  {g g' : ι → Gate} {x y : B.X}

lemma turn_act (hq : q.Sound) (hb : q.Sector Z b)
    {w : Finset ℕ} {a : Gate} (ha : a.On w) (d : Disjoint (bits w) Z)
    (h : ∀ i, g' i * a = a * g i) (x : B.X) :
    q.turn b g' (B.act a x) = q.turn b g x := by
  rw [← hq.turn_left_mul b g a (fun i => (hb.here i).gate_fix ha d) x]
  simp only [Purse.turn, ← B.act_mul, h]

lemma turn_fixed (hq : q.Sound) (hb : q.Sector Z b)
    (hx : B.On S x) (d : Disjoint S Z)
    (nx : B.Neutral x) (fixx : ∀ i, B.act (g i) x = x) :
    q.turn b g x = 0 := by
  simp only [Purse.turn, fixx, (B.fits hb.here d.symm hx).mix_const, hq.cost_neutral nx]

lemma turn_compare (hq : q.Sound) (hb : q.Sector Z b)
    (d : Disjoint Z S) (hx : ∀ i, B.On S (B.act (g i) x))
    (hy : ∀ i, B.On S (B.act (g' i) y))
    {ε : ℝ} (err : ∀ i, dist (B.act (g i) x) (B.act (g' i) y) ≤ ε) :
    q.turn b g' y ≤ q.turn b g x + ε := by
  rw [← sub_le_iff_le_add']
  apply (le_abs_self _).trans
  rw [abs_sub_comm]
  refine (hq.cost_lip ..).trans ?_
  rw [B.d1_mix hb.here d hx hy]
  exact B.sum_len_block_mul_le b (fun i => (d1_dist ..).trans (err i))

lemma turn_cancel (hq : q.Sound) (hb : q.Sector Z b)
    (hx : B.On S x) (nx : B.Neutral x)
    (d : Disjoint S Z) (dst : Disjoint S T) (dt : Disjoint T Z)
    (fixx : ∀ i, B.act (g i) x = x)
    {X : B.L} (hX : ∀ i, B.Here T (B.gate (g i) X)) :
    q.turn b g (cadd x (indic X)) = q.weigh (b.glue (fun i => B.gate (g i) X)) := by
  have de := Finset.disjoint_union_right.mpr ⟨d.symm, dt.symm⟩
  simp only [Purse.turn, B.act_cadd, fixx, B.act_indic]
  rw [B.mix_cadd_left hb.here de (hx.mono Finset.subset_union_left)
    (fun i => (Bank.on_indic.mpr (hX i)).mono Finset.subset_union_right), b.mix_indic]
  exact hq.cost_cancel (Finset.disjoint_union_right.mpr ⟨d,dst⟩)
    (B.here_glue (fun i => (hb.here i).mono Finset.subset_union_left)
      (fun i => (hX i).mono Finset.subset_union_right)) hx nx

end

/-! ## Setting; good low-cost flags -/

variable {m : ℕ}

structure Setting (p : Param) (B : Bank σ) (m : ℕ) where
  s : Separator p B
  Z : Finset (Addr σ)
  q : Purse B
  b : Blocks B.L (Key p)
  scale : ℝ
  M : Gauge B
  z : Reg (Fin m)
  sim : Simultaneous s Z q b scale
  scale_nonneg : 0 ≤ scale
  scale_le : scale ≤ p.P ^ 2
  absb : s.Absorbs M.toMeter
  hq : q.Sound
  hb : q.Sector Z b
  sep : Disjoint (bits s.I) Z
  lo : 8 ≤ m
  hi : (m : ℝ) ≤ p.L
  zi : Disjoint z.bits s.I
  zz : Disjoint (bits z.bits) Z

namespace Setting

variable (t : Setting p B m)

def avoid := t.Z ∪ bits t.s.I ∪ bits t.z.bits

lemma avoid_Z : t.Z ⊆ t.avoid :=
  Finset.subset_union_left.trans Finset.subset_union_left

lemma avoid_I : bits t.s.I ⊆ t.avoid :=
  Finset.subset_union_right.trans Finset.subset_union_left

lemma avoid_z : bits t.z.bits ⊆ t.avoid :=
  Finset.subset_union_right

def low (g : Key p → Gate) (F : B.X) : Prop :=
  t.q.turn t.b g (cadd F (indic t.s.X)) ≤ p.X ^ (-1/16 : ℝ)

/-- Good flags at scale for the low cost estimate. They use only
unreserved addresses; keep glide invariance too. -/
structure Good (x : Reg p.Box) (F : B.X) : Prop where
  fresh : Disjoint (bits x.bits) t.avoid
  support : ∃ S, Disjoint S t.avoid ∧ B.On S F
  neutral : B.Neutral F
  fixed (r) : B.act (glide t.s x r) F = F
  low : t.low (glide t.s x) F

variable {t}

lemma low_act {g g' : Key p → Gate} {F : B.X} (hl : t.low g F)
    {a : Gate} {w : Finset ℕ} (ha : a.On w)
    (dz : Disjoint (bits w) t.Z) (di : Disjoint w t.s.I)
    (conj : ∀ r, g' r * a = a * g r) :
    t.low g' (B.act a F) := by
  rw [low, ← (Bank.on_indic.mpr t.s.here).act_fix ha (disjoint_bits.mpr di),
    ← B.act_cadd, turn_act t.hq t.hb ha dz conj]
  exact hl

namespace Good
variable {x : Reg p.Box} {F F' : B.X}

lemma chord (h : t.Good x F) (k : t.Good x F') (u : unitInterval) :
    t.Good x (chord F F' u) := by
  obtain ⟨S,dS,hS⟩ := h.support
  obtain ⟨T,dT,hT⟩ := k.support
  have d := Finset.disjoint_union_left.mpr ⟨dS,dT⟩
  have hs : B.On (S ∪ T) F := hS.mono Finset.subset_union_left
  have kt : B.On (S ∪ T) F' := hT.mono Finset.subset_union_right
  refine ⟨h.fresh, ⟨_,d,hs.chord kt u⟩, h.neutral.chord k.neutral u, ?_, ?_⟩
  · intro r; rw [B.act_chord, h.fixed, k.fixed]
  · have dz : Disjoint (bits (x.bits ∪ t.s.I)) t.Z := by
      rw [bits_union]
      exact Finset.disjoint_union_left.mpr ⟨h.fresh.mono_right t.avoid_Z, t.sep⟩
    refine (t.hq.turn_chord t.hb (glide_on t.s x) dz.symm
      (d.symm.mono_left t.avoid_Z) t.sep.symm (d.mono_right t.avoid_I)
      t.s.here hs h.neutral kt k.neutral u).trans ?_
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_left h.low (sub_nonneg.mpr u.property.2))
      (mul_le_mul_of_nonneg_left k.low u.property.1)) (le_of_eq (by ring))

lemma fresh_I (h : t.Good x F) : Disjoint x.bits t.s.I :=
  disjoint_bits.mp (h.fresh.mono_right t.avoid_I)

lemma act (h : t.Good x F) {w : Finset ℕ} (dx : Disjoint x.bits w)
    (d : Disjoint (bits w) t.avoid) {a : Gate} (ha : a.On w) :
    t.Good x (B.act a F) := by
  obtain ⟨S,dS,hS⟩ := h.support
  have di : Disjoint w t.s.I := disjoint_bits.mp (d.mono_right t.avoid_I)
  have comm (r) : glide t.s x r * a = a * glide t.s x r := by
    have hg := ha.mono (show _ ⊆ (t.s.y.bits : Set ℕ)ᶜ from
      fun _ h' => Finset.disjoint_left.mp (di.mono_right t.s.sub) h')
    have eq (v) : x (a v) = x v :=
      x.dep fun _ i => ha.out _ (Finset.disjoint_left.mp dx i)
    simpa only [glide, Function.comp_def, eq] using (glide_control h.fresh_I r).subGate_mul hg
  refine ⟨h.fresh, ⟨_, Finset.disjoint_union_left.mpr ⟨dS,d⟩,
    (hS.mono Finset.subset_union_left).act ha Finset.subset_union_right⟩, h.neutral.act _,
    ?_, low_act h.low ha (d.mono_right t.avoid_Z) di comm⟩
  intro r
  rw [← B.act_mul, comm, B.act_mul, h.fixed]

lemma move (h : t.Good x F) (e : Rename σ) (fixe : ∀ a ∈ t.avoid, e a = a) :
    t.Good (x.rename e.bit.toEmbedding) (B.move e F) := by
  have dj {S} (d : Disjoint S t.avoid) : Disjoint (e.map S) t.avoid :=
    (Rename.map_disjoint.mpr d).mono_right (fun a ha => by
      rw [← fixe a ha]; exact Rename.apply_mem_map.mpr ha)
  have eqI : Set.EqOn (e : Addr σ → Addr σ) id (bits (σ := σ) t.s.I) := fun _ i => fixe _ (t.avoid_I i)
  have eqy : t.s.y.rename e.bit.toEmbedding = t.s.y := by
    apply Reg.ext; intro w
    rw [Reg.rename_apply]
    apply t.s.y.dep
    intro i hi
    have he := eqI (bit_mem_bits.mpr (t.s.sub hi))
    rw [Rename.apply_bit] at he
    exact congrArg w (congrArg Addr.index he)
  have gate (r) : Gate.rename e.bit.toEmbedding (glide t.s x r) =
      glide t.s (x.rename e.bit.toEmbedding) r := by
    rw [glide, (glide_control h.fresh_I r).rename_subGate, eqy]; rfl
  have blk (r) : B.rename e (t.b.block r) = t.b.block r := by
    rw [B.rename_congr (t.hb.here r) (r := e) (s := 1)
      (fun _ i => fixe _ (t.avoid_Z i)), map_one]; rfl
  obtain ⟨S,dS,hS⟩ := h.support
  refine ⟨?_, ⟨_, dj dS, hS.move e⟩, h.neutral.move _, ?_, ?_⟩
  · rw [Reg.rename_bits, ← Rename.map_bits]
    exact dj h.fresh
  · intro r; rw [← gate, ← B.move_act, h.fixed]
  · rw [Setting.low, ← (Bank.on_indic.mpr t.s.here).move_fix eqI,
      ← B.move_cadd, ← funext gate, t.hq.turn_rename _ _ _ blk]
    exact h.low

end Good

/-! ## The collision problem -/

open Collision

variable (t)

/-- Meet the comparison demand for each shield. The active window
`w` avoids the reserved addresses. We ask for a map on the larger
window including the separator bits, obtaining the crucial glide
invariance by equivariance. -/
lemma prices (S : Shield t.s) :
    Prices B Twins t.avoid S.H (fun x y => t.Good x (dil t.scale y)) := by
  intro w dw n hn menu ne pos D dp
  have dI := disjoint_bits.mp (dw.mono_right t.avoid_I)
  obtain ⟨P, pneut, plow⟩ := t.sim S w (dw.mono_right t.avoid_Z)
    dI n (fun a h => hn a (t.avoid_Z h)) menu ne pos D dp
  refine ⟨P.restrict Finset.subset_union_left, ?_⟩
  intro c hc x hx u hu dx f hf center cap
  let inp r := cadd (dil c (S.H x r)) (f r)
  have inputs : Inputs B Twins w inp :=
    (((S.inputs x).dil c).mono hx).cadd (hf.mono hu)
  have inputs' : Inputs B Twins (w ∪ t.s.I) inp := inputs.mono Finset.subset_union_left
  change t.Good x (dil t.scale (dil c⁻¹ (P.lam inp)))
  rw [dil_dil t.scale_nonneg (inv_nonneg.mpr (pos c hc).le), ← div_eq_mul_inv]
  refine ⟨dw.mono_left (bits_mono hx),
    ⟨_, Finset.disjoint_insert_left.mpr ⟨hn _, dw⟩,
      (P.on Finset.subset_union_left inputs).dil _⟩,
    (pneut _ inputs').dil _, ?_, plow c hc x hx u hu dx f hf center cap⟩
  intro r
  have fixinp : (fun a => B.act (glide t.s x r) (inp a)) = inp := by
    funext a
    have du : Disjoint (x.bits ∪ t.s.I) u :=
      Finset.disjoint_union_left.mpr ⟨dx,dI.symm.mono_right hu⟩
    unfold inp
    rw [B.act_cadd, B.act_dil, S.act_glide (dI.mono_left hx),
      (hf.step a).supp.act_fix (glide_on ..) (disjoint_bits.mpr du)]
  rw [B.act_dil, ← P.act inputs'
    ((glide_on t.s x r).mono (Finset.union_subset_union hx le_rfl)), fixinp]

def problem : Problem B p (Key p) m where
  x_exists := (reg_box_exists p ∅).nonempty
  z_exists := ⟨t.z⟩
  twins := Twins
  H := hit t.M
  B := bounce t.M p
  N := size (bounce t.M p t.z)
  g x z i := hop x z (vertex i)
  code r i := dot (vertex i) r
  H_inputs := (makeShield t.absb).inputs
  H_center := len_hit t.M
  H_cap := (makeShield t.absb).cap
  B_split := split_bounce t.M p
  B_center := len_bounce t.M p
  B_cap z := (cap_bounce t.M p z).mono (neg_le_neg (by money)) (by money)
  B_size z := size_bounce_eq t.M p z t.z
  N_ge := size_bounce t.M t.hi t.lo t.z
  B_move := move_bounce t.M p
  g_on _ _ := hop_on ..
  g_move d _ e := hop_rename d e.bit.toEmbedding _
  root d r i := (root_error t.M d t.hi (vertex_le i) r).trans (by money)
  diam d r i j h :=
    (diameter_error t.M d t.hi (vertex_le i) (vertex_le j) r h).trans (by money)
  avoid := t.avoid
  Good x y := t.Good x (dil t.scale y)
  convex h k u := by rw [dil_chord]; exact h.chord k u
  move h e he := by rw [← B.move_dil]; exact h.move e he
  act h _ dx d _ ha := by rw [← B.act_dil]; exact h.act dx d ha
  prices := t.prices (makeShield t.absb)

/-! ## Low price -/

variable {t}

/-- From a good flag nearly invariant for hops in an edge direction,
obtain low price for the shifts specified by that direction. -/
lemma price_of_hops {x : Reg p.Box} {F : B.X} (h : t.Good x F)
    {e : Fin p.d → ℤ} (he : IsEdge e)
    (near : ∀ k : ℤ, |(k : ℝ)| ≤ p.L →
      dist (B.act (hop x t.z (k • e)) F) F ≤ p.P ^ (-1 : ℝ)) :
    Price t.s t.q t.b t.z e := by
  intro k hk

  -- Sectorwise actions
  let driftG := drift t.s x t.z (k • e)
  let payG := pay t.s t.z e k
  let a := hop x t.z (k • e)
  let F' := B.act a F
  let R := ramp t.M x

  -- Address bookkeeping. Use a support S also containing x,
  -- then include the probe bits (T), then the separator bits (U).
  obtain ⟨S,hx,dS,hS⟩ : ∃ S, bits x.bits ⊆ S ∧ Disjoint S t.avoid ∧ B.On S F := by
    obtain ⟨_,dS,hS⟩ := h.support
    exact ⟨_, Finset.subset_union_left, Finset.disjoint_union_left.mpr ⟨h.fresh,dS⟩,
      hS.mono Finset.subset_union_right⟩

  let T := S ∪ bits t.z.bits
  let U := bits t.s.I ∪ T
  let W := x.bits ∪ t.z.bits
  let I := t.s.I ∪ t.z.bits

  have WT : bits W ⊆ T := by
    rw [bits_union]; exact Finset.union_subset_union hx le_rfl
  have ST : S ⊆ T := Finset.subset_union_left
  have TU : T ⊆ U := Finset.subset_union_right
  have sub : bits (t.s.I ∪ W) ⊆ U := by
    rw [bits_union]; exact Finset.union_subset_union le_rfl WT
  have IU : bits I ⊆ U := by
    rw [bits_union]; exact Finset.union_subset_union le_rfl Finset.subset_union_right

  have dSi := dS.mono_right t.avoid_I
  have dSz := dS.mono_right t.avoid_z
  have dSI : Disjoint S (bits I) := by
    rw [bits_union]; exact Finset.disjoint_union_right.mpr ⟨dSi,dSz⟩
  have dTi : Disjoint T (bits t.s.I) :=
    Finset.disjoint_union_left.mpr ⟨dSi,disjoint_bits.mpr t.zi⟩
  have dSZ := dS.mono_right t.avoid_Z
  have dTZ : Disjoint T t.Z := Finset.disjoint_union_left.mpr ⟨dSZ,t.zz⟩
  have dUZ : Disjoint U t.Z := Finset.disjoint_union_left.mpr ⟨t.sep,dTZ⟩

  have oa : a.On W := hop_on ..
  have od (r) : (driftG r).On (t.s.I ∪ W : Finset ℕ) := drift_on ..
  have op (r) : (payG r).On I := pay_on ..
  have oT : B.On T F' := (hS.mono ST).act oa WT
  have oR : B.On S R := (ramp_on t.M x).mono hx
  have nR : B.Neutral R := ramp_neutral t.M x
  have oX : B.On U (indic t.s.X) :=
    (Bank.on_indic.mpr t.s.here).mono Finset.subset_union_left

  -- Transport by the hop and add a ramp.
  have after : t.low driftG F' :=
    low_act h.low oa (dTZ.mono_left WT) (disjoint_bits.mp (dTi.mono_left WT))
      (drift_hop h.fresh_I t.zi _)
  have free : t.q.turn t.b driftG R = 0 :=
    turn_fixed t.hq t.hb oR dSZ nR (fun _ => ramp_fix t.M h.fresh_I _)
  have total : t.low driftG (cadd F' R) := by
    refine (t.hq.turn_add' t.hb od (dUZ.symm.mono_right sub) dTZ.symm t.sep.symm
      dTi t.s.here oT (h.neutral.act a) (oR.mono ST) nR).trans ?_
    rw [free, add_zero]; exact after

  -- Restore F and change to pay gate with only a small error;
  -- `compare_move` uses glide invariance, rare shifts and absorption.
  have lowPay :
      t.q.turn t.b payG (cadd (cadd F R) (indic t.s.X)) ≤ p.X ^ (-1/32 : ℝ) := by
    refine (turn_compare t.hq t.hb dUZ.symm
      (fun r => (((oT.cadd (oR.mono ST)).mono TU).cadd oX).act (od r) sub)
      (fun r => (((hS.cadd oR).mono (ST.trans TU)).cadd oX).act (op r) IU)
      (fun r => compare_move t.absb h.fresh_I t.zi
        (disjoint_bits.mp (dSz.mono_left hx)) t.hi he hk r
        hS hx dSi dSz (h.fixed r) (near k hk))).trans ?_
    exact (add_le_add total le_rfl).trans (by money)

  -- External cancellation gives the desired price.
  have here (r) : B.Here (bits I) (B.gate (payG r) t.s.X) :=
    (t.s.here.mono (bits_mono Finset.subset_union_left)).gate (op r) le_rfl
  rw [turn_cancel t.hq t.hb (hS.cadd oR) (h.neutral.cadd nR) dSZ dSI
    (dUZ.mono_left IU) (fun r => (hS.cadd oR).act_fix (op r) dSI.symm) here] at lowPay
  exact lowPay

lemma conclude (t : Setting p B m) (target : Target.{v}) :
    ∃ e, IsEdge e ∧ Price t.s t.q t.b t.z e := by
  obtain ⟨x, z, dxz, _, _, S, dS, dz, y, good, _, supp, i, j, ne, col⟩ :=
    target t.problem
  change t.Good x (dil t.scale y) at good
  refine ⟨_, vertex_edge ne, price_of_hops good (vertex_edge ne) (fun _ hk => ?_)⟩
  exact dist_act_edge dxz (disjoint_bits.mp (good.fresh.mono_right t.avoid_z))
    supp dz (dS.mono_right t.avoid_z) col t.scale_nonneg t.scale_le hk

end Setting

public theorem signedThm [Collision.Theorem] : Theorem where
  signed {_ _ _} s Z q b scale M {_} probe sim nn le ha hq hb sep lo hi zi zz :=
    Setting.conclude
      ⟨s, Z, q, b, scale, M, probe, sim, nn, le, ha, hq, hb, sep, lo, hi, zi, zz⟩
      Collision.Theorem.collision

end OAI.NumberTheory.BSD.C14.Signed
