module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.PhaseDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RawMix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-!
Mixed space operations and action coherence.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
open H.Row _root_.Filter Filter CAT Info

variable {S : World} {X Y G H : Type}
variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable [Finite G] [Nonempty G] [Finite H] [Nonempty H]

section Fog

theorem perm_val_ghost (r : Reindex (S.fullReg G) (S.fullReg H)) (t : ℝ) :
    r ◂ₛ (S.ghost G t).val = (S.ghost H t).val := by
  simp [val_ghost, perm_bare]

theorem ten_val_ghost (t : ℝ) :
    Block.join S.a.lam G H ◂ₛ ((S.ghost G t).val ⊗ₛ (S.ghost H t).val) =
      (S.ghost (G × H) t).val := by
  simp [val_ghost, ten_bare, perm_bare,
    S.a.ten_q (S.rated_fullReg G) (S.rated_fullReg H)]

theorem val_ghost_zero : (S.ghost G 0).val = 0 := by
  simp [val_ghost, Space.bare_zero]

theorem dist_ghost (s t : ℝ) :
    dist (S.ghost G s) (S.ghost G t) = |s - t| * √(2 * bits G) := by
  rw [Neb.dist_def, val_ghost, val_ghost]
  have h := S.edist_bare (fun _ => S.a.q (S.fullReg G) (S.k*s))
    (fun _ => S.a.q _ (S.k*t))
  rw [tendsto_nhds_unique h tendsto_const_nhds]

  have := S.μ_pos
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  have := bits_nonneg G
  rw [mul_pow, Ambient.dist_q_sq, rate_fullReg, mul_pow, sq_abs, Real.sq_sqrt (by positivity), μ,
    div_pow, Real.sq_sqrt (by norm_num)]
  have := S.k_pos
  field_simp

theorem mix_ghost {t : ℝ} (ht : t ∈ Set.Icc 0 1) (a b : ℝ) :
    mix t (S.ghost G a) (S.ghost G b) = S.ghost G ((1-t)*a+t*b) :=
  Axis.mix_eq ⟨S.ghost G, _, dist_ghost⟩ ht a b

namespace Sky

variable (x y : S.Sky X)

@[simp] theorem val_fog (t : ℝ) :
    (x.fog G t).val = x.space ⊗ₛ (S.ghost G t).val := by rw [fog_eq]; rfl

theorem dist_fog_sq (a b : ℝ) :
    dist (x.fog G a) (y.fog G b) ^ 2 = dist x y ^ 2 + dist (S.ghost G a) (S.ghost G b) ^ 2 := by
  simp [fog_eq, Neb.dist_sq_ten]

@[simp] theorem dist_fog (a : ℝ) : dist (x.fog G a) (y.fog G a) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [dist_fog_sq])

theorem isometry_fog (G : Type) [Finite G] [Nonempty G] (a : ℝ) :
    Isometry (fun x : S.Sky X => x.fog G a) :=
  Isometry.of_dist_eq (fun _ _ => dist_fog ..)

theorem mix_fog {t : ℝ} (ht : t ∈ Set.Icc 0 1) (a b : ℝ) :
    mix t (x.fog G a) (y.fog G b) = (mix t x y).fog G ((1-t)*a+t*b) := by
  simp only [fog_eq, neb_mix, ← mix_ghost ht]
  exact (IsTensor.map_mix ⟨Neb.dist_sq_ten⟩ ..).symm

end Sky
end Fog

namespace Neb

section Action

variable (p q : Pulse X G) (z z' : S.Mix X G)

@[simp] theorem pulse_one : z.pulse 1 = z :=
  Neb.ext ((z.pulse_pattern 1).unique (by
    rw [show (fun m i => MatU.block ((1:Pulse X G) m i)) = (fun _ _ => 1) from
      funext fun _ => funext fun _ => MatU.block_one]
    exact .one _ _))

theorem pulse_mul : z.pulse (p*q) = (z.pulse q).pulse p := by
  apply Neb.ext
  rw [val_pulse, val_pulse, val_pulse,
    show (p*q).gate S.e = _ from funext fun m => Pulse.gate_mul p q S.e m, Space.act_trans]

@[simp] theorem pulse_inv_pulse : (z.pulse p).pulse p⁻¹ = z := by simp [← pulse_mul]

@[simp] theorem pulse_pulse_inv : (z.pulse p⁻¹).pulse p = z := by simp [← pulse_mul]

theorem isometry_pulse : Isometry (pulse (S:=S) p) := by
  exact Isometry.of_dist_eq (fun _ _ => by simp [pulse_eq])

@[simp] theorem dist_pulse : dist (z.pulse p) (z'.pulse p) = dist z z' :=
  (isometry_pulse _).dist_eq ..

theorem pulse_congr {p q : Pulse X G}
    (he : ∀ᶠ m in deep, ∀ᶠ i in S.e.u, p m i = q m i) :
    z.pulse p = z.pulse q :=
  Neb.ext ((z.pulse_pattern p).unique_of_eventually (z.pulse_pattern q)
    (he.mono fun _ hm => hm.mono fun _ hi => congrArg MatU.block hi))

theorem pulse_scalar (d : ℕ → ℕ → ℂˣ)
    (hp : ∀ m i a, p m i a = MatU.scalar G (d m i)) : z.pulse p = z := by
  apply Neb.ext
  refine (z.pulse_pattern p).unique ?_
  simp only [fun m i => funext (hp m i), MatU.block_const, MatU.one_kron_scalar]
  exact .scalar _ _ _

variable (f g : X → MatU G)

@[simp] theorem pulse_const : z.pulse (.const f) = z.wave f := rfl

@[simp] theorem wave_one : z.wave 1 = z := pulse_one z

theorem wave_mul : z.wave (f*g) = (z.wave g).wave f := pulse_mul (.const f) (.const g) z

@[simp] theorem wave_inv_wave : (z.wave f).wave f⁻¹ = z := by simp [← wave_mul]

@[simp] theorem wave_wave_inv : (z.wave f⁻¹).wave f = z := by simp [← wave_mul]

theorem isometry_wave : Isometry (wave (S:=S) f) := isometry_pulse _

@[simp] theorem dist_wave : dist (z.wave f) (z'.wave f) = dist z z' :=
  (isometry_wave _).dist_eq ..

@[simp] theorem wave_scalar (d : ℂˣ) : z.wave (fun _ => MatU.scalar G d) = z :=
  pulse_scalar _ _ (fun _ _ => d) (fun _ _ _ => rfl)

end Action

section Relabel

variable (e : X ≃ Y) (d : G ≃ H) (z z' : S.Mix X G)

@[expose] def relay (S : World) (e : X ≃ Y) (d : G ≃ H) :
    Reindex (S.fullReg X * S.fullReg G) (S.fullReg Y * S.fullReg H) :=
  (Block.letters S.a.lam e).mul (Block.letters S.a.lam d)

private theorem relay_base :
    relay S e d ◂ₛ (S.bank X ⊗ₛ 0) = S.bank Y ⊗ₛ 0 := by
  simp [relay, Space.perm_mul, bank]

/-- Relabel both sides letterwise. -/
def relabel : S.Mix Y H :=
  (relay S e d ◂ₛ z).rebase (by simp [relay_base])

@[simp] theorem val_relabel :
    (z.relabel e d).val = relay S e d ◂ₛ z.val := by rfl

theorem isometry_relabel : Isometry (relabel (S:=S) e d) := by
  intro a b
  simp only [← edist_val, val_relabel, Space.edist_perm]

@[simp] theorem dist_relabel : dist (z.relabel e d) (z'.relabel e d) = dist z z' :=
  (isometry_relabel _ _).dist_eq ..

@[simp] theorem relabel_symm_relabel :
    (z.relabel e d).relabel e.symm d.symm = z := by
  apply Neb.ext
  rw [val_relabel, val_relabel]
  exact z.val.perm_symm_perm _

@[simp] theorem relabel_fog (x : S.Sky X) (t : ℝ) :
    (x.fog G t).relabel e d = (e ◂ₛ x).fog H t := by
  apply Neb.ext
  rw [val_relabel, Sky.val_fog, Sky.val_fog, relay, Space.perm_mul, perm_val_ghost,
    Sky.space_perm]

theorem relabel_pulse (p : Pulse X G) :
    (z.pulse p).relabel e d = (z.relabel e d).pulse ((p.pull e.symm).reindex d) := by
  apply Neb.ext
  symm
  apply (pulse_pattern ..).unique
  rw [val_relabel, val_relabel]
  apply ((z.pulse_pattern p).perm (relay S e d)).reframe (e.prodCongr d)
  · funext i; ext a; funext j
    exact Prod.ext (e.apply_symm_apply (a.1 j)) (d.apply_symm_apply (a.2 j))
  · intro m i
    exact MatU.reindex_block ..

theorem relabel_wave (f : X → MatU G) :
    (z.wave f).relabel e d = (z.relabel e d).wave (fun y => (f (e.symm y)).reindex d) :=
  relabel_pulse e d z (.const f)

theorem wave_perm (σ : G ≃ G) : z.wave (fun _ => MatU.perm σ) = z.relabel (.refl _) σ := by
  apply Neb.ext
  apply (wave_pattern ..).unique
  rw [val_relabel]
  simp only [MatU.block_perm]
  exact .permute ..

end Relabel

private theorem join_bank :
    Block.join S.a.lam X Y ◂ₛ (S.bank X ⊗ₛ S.bank Y) = S.bank (X × Y) := by
  simp [bank, S.ten_mast (S.rated_fullReg X) (S.rated_fullReg Y)]

section Aux

variable (S X Y G) in
@[expose] def auxRoute :
    Reindex (S.fullReg X * S.fullReg G * S.fullReg Y)
      (S.fullReg (X × Y) * S.fullReg G) :=
  (((Reindex.assoc _ _ _).trans
    ((Reindex.refl _).mul (.swap _ _))).trans (Reindex.assoc _ _ _).symm).trans
      ((Block.join S.a.lam X Y).mul (.refl _))

variable (z : S.Mix X G) (y : S.Sky Y)

private theorem aux_base :
    auxRoute S X Y G ◂ₛ (S.bank X ⊗ₛ 0 ⊗ₛ S.bank Y) = S.bank (X × Y) ⊗ₛ 0 := by
  rw [← join_bank]
  dance
  intros; rfl

/-- Append a classical wire. -/
def aux : S.Mix (X × Y) G :=
  (auxRoute S X Y G ◂ₛ (z ⊗ₛ y.neb)).rebase (by simp [aux_base])

@[simp] theorem val_aux :
    (z.aux y).val = auxRoute S X Y G ◂ₛ (z.val ⊗ₛ y.space) := by rfl

theorem isTensor_aux : IsTensor (aux (S:=S) (X:=X) (G:=G) (Y:=Y)) :=
  ⟨fun _ _ _ _ => by simp [aux, dist_sq_ten]⟩

@[simp] theorem aux_fog (x : S.Sky X) (t : ℝ) :
    (x.fog G t).aux y = (x ⊗ₛ y).fog G t := by
  apply Neb.ext
  rw [val_aux, Sky.val_fog, Sky.val_fog, Sky.space_ten]
  dance
  intros; rfl

theorem aux_pulse (p : Pulse X G) :
    (z.pulse p).aux y = (z.aux y).pulse (p.pull Prod.fst) := by
  apply Neb.ext
  symm
  apply (pulse_pattern ..).unique
  rw [val_aux, val_aux]
  let e : (X × G) × Y ≃ (X × Y) × G :=
    ⟨fun ((x,g),y) => ((x,y),g), fun ((x,y),g) => ((x,g),y), fun _ => rfl, fun _ => rfl⟩
  apply (((z.pulse_pattern p).ten (.id y.space)).perm _).reframe e (by rfl)
  intro m i
  classical
  ext ⟨⟨x,u⟩,a⟩ ⟨⟨y',v⟩,b⟩
  simp [e, MatU.block_apply, MatU.mat_one, Matrix.one_apply, ite_and]
  split_ifs <;> rfl

theorem aux_wave (f : X → MatU G) :
    (z.wave f).aux y = (z.aux y).wave (fun i => f i.1) :=
  aux_pulse z y (.const f)

end Aux

section Enlarge

variable (S X G H) in
@[expose] def enlargeRoute :
    Reindex (S.fullReg X * S.fullReg G * S.fullReg H)
      (S.fullReg X * S.fullReg (G × H)) :=
  (Reindex.assoc _ _ _).trans ((Reindex.refl _).mul (Block.join S.a.lam G H))

variable (z : S.Mix X G) (y : S.Quantum H)

private theorem enlarge_base :
    enlargeRoute S X G H ◂ₛ (S.bank X ⊗ₛ 0 ⊗ₛ 0) = S.bank X ⊗ₛ 0 := by
  simp [enlargeRoute, Space.perm_trans, Space.ten_assoc, Space.perm_mul]

/-- Append a quantum wire. -/
def enlarge : S.Mix X (G × H) :=
  (enlargeRoute S X G H ◂ₛ (z ⊗ₛ y)).rebase (by simp [enlarge_base])

@[simp] theorem val_enlarge :
    (z.enlarge y).val = enlargeRoute S X G H ◂ₛ (z.val ⊗ₛ y.val) := by rfl

theorem isTensor_enlarge : IsTensor (enlarge (S:=S) (X:=X) (G:=G) (H:=H)) :=
  ⟨fun _ _ _ _ => by simp [enlarge, dist_sq_ten]⟩

@[simp] theorem enlarge_fog (x : S.Sky X) (t : ℝ) :
    (x.fog G t).enlarge (S.ghost H t) = x.fog (G × H) t := by
  apply Neb.ext
  rw [val_enlarge, Sky.val_fog, Sky.val_fog, ← ten_val_ghost]
  dance
  intros; rfl

theorem enlarge_pulse (p : Pulse X G) :
    (z.pulse p).enlarge y = (z.enlarge y).pulse (p.kron 1) := by
  apply Neb.ext
  symm
  apply (pulse_pattern ..).unique
  rw [val_enlarge, val_enlarge]
  exact (((z.pulse_pattern p).ten (.id y.val)).perm _).reframe (Equiv.prodAssoc ..)
    (by rfl) (fun m i => MatU.block_kron (p m i) _)

theorem enlarge_wave (f : X → MatU G) :
    (z.wave f).enlarge y = (z.enlarge y).wave (fun i => (f i).kron 1) :=
  enlarge_pulse z y (.const f)

end Enlarge

section Pair

variable (S X Y G H) in
@[expose] def coupleRoute :
    Reindex (S.fullReg X * S.fullReg G * (S.fullReg Y * S.fullReg H))
      (S.fullReg (X × Y) * S.fullReg (G × H)) :=
  (braid _ _ _ _).trans ((Block.join S.a.lam X Y).mul (Block.join S.a.lam G H))

variable (z : S.Mix X G) (w : S.Mix Y H)

private theorem couple_base :
    coupleRoute S X Y G H ◂ₛ (S.bank X ⊗ₛ 0 ⊗ₛ (S.bank Y ⊗ₛ 0)) =
      S.bank (X × Y) ⊗ₛ 0 := by
  have h : Block.join S.a.lam G H ◂ₛ ((0 : S.Space _) ⊗ₛ (0 : S.Space _)) = 0 := by simp
  rw [← join_bank, ← h]
  dance
  intros; rfl

/-- Joint pair, tensoring both sides. -/
def couple : S.Mix (X × Y) (G × H) :=
  (coupleRoute S X Y G H ◂ₛ (z ⊗ₛ w)).rebase (by simp [couple_base])

@[simp] theorem val_couple :
    (z.couple w).val = coupleRoute S X Y G H ◂ₛ (z.val ⊗ₛ w.val) := by rfl

theorem isTensor_couple : IsTensor (couple (S:=S) (X:=X) (G:=G) (Y:=Y) (H:=H)) :=
  ⟨fun _ _ _ _ => by simp [couple, dist_sq_ten]⟩

@[simp] theorem couple_fog (x : S.Sky X) (y : S.Sky Y) (t : ℝ) :
    (x.fog G t).couple (y.fog H t) = (x ⊗ₛ y).fog (G × H) t := by
  apply Neb.ext
  rw [val_couple, Sky.val_fog, Sky.val_fog, Sky.val_fog, Sky.space_ten, ← ten_val_ghost]
  dance
  intros; rfl

theorem couple_pulse (p : Pulse X G) (q : Pulse Y H) :
    (z.pulse p).couple (w.pulse q) =
      (z.couple w).pulse ((p.pull Prod.fst).kron (q.pull Prod.snd)) := by
  apply Neb.ext
  symm
  apply (pulse_pattern ..).unique
  rw [val_couple, val_couple]
  exact (((z.pulse_pattern p).ten (w.pulse_pattern q)).perm _).reframe
    (Equiv.prodProdProdComm ..) (by rfl)
      (fun m i => MatU.block_kron_block (p m i) (q m i))

theorem couple_wave (f : X → MatU G) (g : Y → MatU H) :
    (z.wave f).couple (w.wave g) =
      (z.couple w).wave (fun i => (f i.1).kron (g i.2)) :=
  couple_pulse z w (.const f) (.const g)

end Pair

end Neb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
