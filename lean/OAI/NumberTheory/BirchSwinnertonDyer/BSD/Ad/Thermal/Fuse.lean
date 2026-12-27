module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Ticker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Flash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.RawMix

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Tactic.Tactic

/-!
# Control-transfer to a hot shear

Reduces `Supply` to the displacement bound for the one hot/cold
crossing shear `flash`. Use one cold spectator and hot pair.
A spin phase on the cold wire lets us put a label-dependent phase
onto that shear. Then compose by commutator through a third hot
state; duplicate on both cold states; and remove spectators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open World MatU Real

abbrev tray (S : World) := S.fullReg Hot * S.fullReg Bit

def snow (S : World) : Core S.e (tray S) :=
  S.a.q (S.fullReg Hot) S.k ⊗ₛ (0 : Core S.e (S.fullReg Bit))

def Frost (S : World) (z : ℂ) (r : ℝ) : Prop :=
  ∀ g : Gate S.e (tray S) (tray S),
    g.HasPattern (Block.join S.e.lam Hot Bit) (fun _ => flash z) →
    S.μ * dist (snow S) ((snow S).act g) ≤ r

def Climate : Prop :=
  ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ ∀ (S : World) (a : ℝ), 0 ≤ a →
    Frost S (exp (-a*S.k)) (b * exp (-c*a))

variable {S : World} {X : Type} [Finite X] [Nonempty X]

def deck (x : S.Sky X) : S.Mix X Triple :=
  (x.fog Hot 1).enlarge (S.ghost Bit 0)

def Fuel (x : S.Sky X) (u : Key X → MatU Triple) (a : ℝ) : Prop :=
  ∃ p : Pulse X Triple, (∀ m i y, p m i y = u (m,i,y)) ∧
    dist (deck x) ((deck x).pulse p) ≤ a

namespace Fuel
open Neb
variable {x : S.Sky X} {a b : ℝ} {u v : Key X → MatU Triple}

theorem congr (h : Fuel x u a) (e : ∀ y, u y = v y) : Fuel x v a :=
  (funext e : u = v) ▸ h

theorem mul (h : Fuel x u a) (k : Fuel x v b) :
    Fuel x (fun y => u y * v y) (a+b) := by
  obtain ⟨p,e,hp⟩ := h
  obtain ⟨q,f,hq⟩ := k
  refine ⟨p*q,fun _ _ _ => by dsimp only; rw [← e,← f]; rfl,?_⟩
  rw [pulse_mul]
  apply (dist_triangle _ ((deck x).pulse p) _).trans
  rw [dist_pulse]
  exact add_le_add hp hq

theorem inv (h : Fuel x u a) : Fuel x (fun y => (u y)⁻¹) a := by
  obtain ⟨p,e,hp⟩ := h
  refine ⟨p⁻¹,fun _ _ _ => by dsimp only; rw [← e]; rfl,?_⟩
  rw [← dist_pulse p,pulse_pulse_inv,dist_comm]
  exact hp

theorem conj (h : Fuel x u a) (k : Fuel x v 0) :
    Fuel x (fun y => v y * u y * (v y)⁻¹) a := by
  simpa using (k.mul h).mul k.inv

theorem hot {u : ℕ → ℕ → X → MatU Hot} (h : x.Pays 1 u a) :
    Fuel x (fun y => (u y.1 y.2.1 y.2.2).kron 1) a := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.kron 1,fun _ _ _ => rfl,?_⟩
  unfold deck
  rw [← enlarge_pulse,(isTensor_enlarge.isometry_left _).dist_eq]
  exact hp

theorem unhot (p : Pulse X Hot)
    (h : Fuel x (fun y => (p y.1 y.2.1 y.2.2).kron 1) a) :
    x.Pays 1 p.val a := by
  obtain ⟨q,e,h⟩ := h
  have : q = p.kron 1 := by ext; simp [e]
  subst q
  unfold deck at h
  rw [← enlarge_pulse,(isTensor_enlarge.isometry_left _).dist_eq] at h
  exact ⟨p,rfl,h⟩

private theorem swap (x : S.Sky X) :
    (((x.fog Bit 0).enlarge (S.ghost Hot 1)).relabel (.refl _) (Equiv.prodComm ..)) =
      deck x := by
  apply Neb.ext
  unfold deck
  rw [val_relabel,val_enlarge,val_enlarge,Sky.val_fog,Sky.val_fog]
  dance
  intros; rfl

theorem cold {u : ℕ → ℕ → X → MatU Bit} (h : x.Pays 0 u a) :
    Fuel x (fun y => (1 : MatU Hot).kron (u y.1 y.2.1 y.2.2)) a := by
  obtain ⟨p,rfl,h⟩ := h
  let q := p.kron (1 : Pulse X Hot)
  refine ⟨(q.pull (Equiv.refl X).symm).reindex (Equiv.prodComm ..),
    fun _ _ _ => kron_swap .., ?_⟩
  unfold q
  rw [← swap, ← relabel_pulse, dist_relabel, ← enlarge_pulse,
    (isTensor_enlarge.isometry_left _).dist_eq]
  exact h

theorem perms (x : S.Sky X) (σ : Equiv.Perm Hot) (ρ : Equiv.Perm Bit) :
    Fuel x (fun _ => (perm σ).kron (perm ρ)) 0 := by
  have h := hot (Sky.Pays.unitary x 1 (fun _ _ => .perm σ))
  have k := cold (Sky.Pays.unitary x 0 (fun _ _ => .perm ρ))
  simpa [← mul_kron_mul] using h.mul k

private abbrev route (S : World) := Block.join S.e.lam Hot Bit

private theorem deck_val (x : S.Sky X) :
    (deck x).val =
      x.space ⊗ₛ (route S ◂ₛ S.bare (fun _ => snow S)) := by
  have e : (S.ghost Hot 1).val ⊗ₛ (S.ghost Bit 0).val = S.bare (fun _ => snow S) := by
    rw [val_ghost,val_ghost,ten_bare]
    simp [snow]
  rw [deck,val_enlarge,Sky.val_fog,← e]
  dance
  intros; rfl

private theorem snowy {z : ℂ} (h : Frost S z a) :
    ∃ y : S.Space (tray S),
      PatternAct (route S) (fun _ _ => flash z) (S.bare (fun _ => snow S)) y ∧
      edist (S.bare (fun _ => snow S)) y ≤ ENNReal.ofReal a := by
  let g : Gate S.e (tray S) (tray S) :=
    .fromPattern (route S) (fun _ => flash z) ⟨_,fun _ => flash_bound z⟩
  have p : g.HasPattern (route S) (fun _ => flash z) := Gate.hasPattern ..
  refine ⟨_, PatternAct.ofGate (fun _ => g) (fun _ => p) _,?_⟩
  rw [act_bare]
  exact le_of_tendsto (S.edist_bare ..)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_le_ofReal (h g p))

theorem spark (x : S.Sky X) {z : ℂ} (h : Frost S z a) (ha : 0 ≤ a) :
    Fuel x (fun _ => flash z) a := by
  obtain ⟨y,p,k⟩ := snowy h
  let c := Pulse.const (fun _ : X => flash z)
  refine ⟨c,fun _ _ _ => rfl,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff ha,← edist_dist,← edist_val]
  have e : ((deck x).pulse c).val = x.space ⊗ₛ (route S ◂ₛ y) := by
    apply (pulse_pattern ..).unique
    rw [deck_val]
    apply ((PatternAct.id x.space).ten (p.perm (route S))).reframe (Equiv.refl _)
    · funext i; ext; rfl
    intro _ _
    rw [MatU.reindex_refl]
    exact (block_const _).symm
  rw [e,deck_val,Space.edist_ten_left,Space.edist_perm]
  exact k

theorem flash_disk (hx : x.Lower 0)
    {r : ℝ} (h : Fuel x (fun _ => flash r) a)
    (t : Key X → ℂ) (ht : ∀ y, ‖t y‖ ≤ 2*r) :
    Fuel x (fun y => flash (t y)) (a+a) := by
  have l (w : Key X → ℂˣ) (hw : ∀ y, ‖(w y:ℂ)‖ = 1) :
      Fuel x (fun y => flash ((w y:ℂ)^2*r)) a :=
    (h.conj (cold (hx.pays_spin (u:=fun m i y => w (m,i,y)) (fun _ _ _ => hw _)))).congr
      (fun _ => flash_spin ..)
  choose w v hw hv e using fun y => exists_spin_sub (ht y)
  exact ((l w hw).mul (l v hv).inv).congr (fun y => by rw [flash_sub,e y])

theorem moved {t : Key X → ℂ} (h : Fuel x (fun y => flash (t y)) a)
    {i j : Hot} {m n : Bit} (ij : i ≠ j) (mn : m ≠ n) :
    Fuel x (fun y => tx (show (i,m) ≠ (j,n) by simp [ij]) (t y)) a := by
  obtain ⟨σ,ρ,e⟩ := flash_move ij mn
  exact (h.conj (perms x σ ρ)).congr (fun _ => e _)

theorem light (hx : x.Lower 0) {r : ℝ} (pr : 0 < r)
    (h : Fuel x (fun _ => flash r) a)
    (t : Key X → ℂ) (ht : ∀ y, ‖t y‖ ≤ r*r) :
    Fuel x (fun y =>
      ((high (t y)).kron (1 : BitGate)).kron (1 : BitGate)) (24*a) := by
  have d := flash_disk hx h (fun y => t y / r) (fun y => by
    rw [norm_div,Complex.norm_real,norm_of_nonneg pr.le, div_le_iff₀ pr]
    nlinarith [ht y])
  have left {i j k : Hot} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
      {m n : Bit} (mn : m ≠ n) :
      Fuel x (fun y => tx (show (i,m) ≠ (k,m) by simp [ik]) (t y)) (6*a) := by
    have l := h.moved ij mn
    have u := d.moved jk mn.symm
    rw [show 6*a = a+(a+a)+a+(a+a) by ring]
    apply (((l.mul u).mul l.inv).mul u.inv).congr
    intro y
    rw [tx_comm _ _ (by simp [ik]), mul_div_cancel₀ _ (by exact_mod_cast pr.ne')]
  have pair {i j k : Hot} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
      Fuel x (fun y => (tx ik (t y)).kron (1 : BitGate)) (12*a) := by
    have ne : (0:Bit) ≠ 1 := by decide
    rw [show 12*a = 6*a+6*a by ring]
    exact ((left ij jk ik ne).mul (left ij jk ik ne.symm)).congr (fun _ => tx_both ik _)
  have p := pair (i:=(0,0)) (j:=(0,1)) (k:=(1,0)) (by decide) (by decide) (by decide)
  have q := pair (i:=(0,1)) (j:=(0,0)) (k:=(1,1)) (by decide) (by decide) (by decide)
  rw [show 24*a = 12*a+12*a by ring]
  apply (p.mul q).congr
  intro y
  rw [← mul_kron_mul,one_mul,tx_both (by decide),tx_high]

end Fuel

theorem Climate.supply (cl : Climate) : Supply := by
  obtain ⟨b,c,hb,hc,f⟩ := cl
  refine ⟨24*b,c/2,by positivity,by positivity,?_⟩
  intro S X _ _ x hx a ha t ht
  have k := Fuel.light hx (exp_pos _)
    (Fuel.spark x (f S (a/2) (by positivity)) (by positivity)) t
    (fun y => (ht y).trans_eq (by rw [← exp_add]; congr 1; ring))
  let p : Pulse X Bit := ⟨fun m i y => high (t (m,i,y)),_,
    fun _ _ _ => (bound_high _).mono (ht _)⟩
  rw [mul_assoc,show -(c/2)*a = -c*(a/2) by ring]
  exact Sky.Pays.of_kron_one (H:=Bit) (Fuel.unhot (p.kron 1) k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
