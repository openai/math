module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Bridge

/-!
# Cloud primitive laws

A small basis of operations and laws for the cloud. For end users.
For the subsequent basic API about GL/carry/tensors/leak we build on
these primitives, together with CAT and shift theory.
See B/API.lean.

Carrier types: `A : Slot` (family of finite labels), `BasisChange B A`
(invertible operator A → B), `Env`; `Cloud e A`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open H.Row Mat H2

variable {A B C D : Slot} [Live A] [Live B] [Live C] [Live D] {e : Env}

theorem Env.admits (h : e.Peers A B) {f : Op B A} (hf : e.Tame f) : e.Admits f := by
    exact Program.admits_tame h hf

theorem Env.ready_iff (u : BasisChange B A) :
    e.Ready u ↔ e.Admits u.mat ∧ e.Admits u.inv := by
    exact Program.ready_iff u

namespace Cloud

variable {f : Op B A} {X : Cloud e A} {Y : Cloud e B} {Z : Cloud e C}

theorem Carry.mm {g : Op C B} (hf : X.Carry f Y) (hg : Y.Carry g Z) :
    X.Carry (g ◆ f) Z := by
    obtain ⟨_, p, h, -⟩ := X.approaches.realize Y.approaches hf
    obtain ⟨_, q, k, -⟩ := p.realize Z.approaches hg
    refine X.approaches.carry q (hf.admits.peers.trans hg.admits.peers) (fun n => ?_)
    rw [← Program.push_push]
    exact (Program.push_mono g (h n)).trans (k n)

theorem Carry.add {g} (hf : X.Carry f Y) (hg : X.Carry g Y) : X.Carry (f + g) Y := by
    obtain ⟨_, p, h, -⟩ := X.approaches.realize Y.approaches hf
    obtain ⟨_, q, k, l⟩ := X.approaches.realize p hg
    exact X.approaches.carry q hf.admits.peers (fun n =>
      (Program.push_add _ f g).trans (sup_le ((h n).trans (l n)) (k n)))

theorem Carry.zero (h : e.Peers A B) : X.Carry 0 Y := by
    exact X.approaches.carry Y.approaches h (by simp)

theorem carry_one {X' : Cloud e A} : X.Carry 1 X' ↔ X ≤ X' := by
    have p := X.approaches
    constructor
    · intro h
      obtain ⟨_, q, k, -⟩ := p.realize X'.approaches h
      exact p.le q (by simpa using k)
    · intro h
      have q := p.sup X'.approaches
      rw [sup_eq_right.mpr h] at q
      exact p.carry q .refl (fun _ => by rw [Program.push_one]; exact le_sup_left)

theorem Carry.kron {g} {W : Cloud e D} (hf : X.Carry f Y) (hg : Z.Carry g W) :
    (X.ten Z).Carry (f ⍟ g) (Y.ten W) := by
    obtain ⟨_, p, h, -⟩ := X.approaches.realize Y.approaches hf
    obtain ⟨_, q, k, -⟩ := Z.approaches.realize W.approaches hg
    exact (X.approaches.ten Z.approaches).carry (p.ten q)
      (hf.admits.peers.mul hg.admits.peers) (fun n =>
        Program.ten_carry (p.ok n).pp.rep (q.ok n).pp.rep (h n) (k n))

theorem Carry.cost {s} (h : e.Peers A B) (hf : e.Cost f s) :
    Carry (e:=e) 0 f (shift s 0) := by
    exact Approaches.zero.carry (Approaches.zero.shift s) h (fun _ => Program.cost_root hf)

theorem carry_lift (s) (X : Cloud e A) :
    X.Carry (e.lift A s).mat (shift s X) := by
    exact X.approaches.carry (X.approaches.shift s) .refl (fun _ => le_rfl)

theorem carry_extend (hf : e.Admits f) (g : Op C B) :
    (X.extend f Y).Carry g Z ↔ X.Carry (g ◆ f) Z ∧ Y.Carry g Z := by
    have p := X.approaches.extend Y.approaches hf
    constructor
    · intro h
      obtain ⟨_, q, k, -⟩ := p.realize Z.approaches h
      exact ⟨X.approaches.carry q (hf.peers.trans h.admits.peers) (fun n =>
          ((Program.push_extend_le ..).mp (k n)).1),
        Y.approaches.carry q h.admits.peers (fun n =>
          ((Program.push_extend_le ..).mp (k n)).2)⟩
    · rintro ⟨h, k⟩
      obtain ⟨_, q, l, -⟩ := X.approaches.realize Z.approaches h
      obtain ⟨_, r, m, t⟩ := Y.approaches.realize q k
      exact p.carry r k.admits.peers (fun n =>
        (Program.push_extend_le ..).mpr ⟨(l n).trans (t n), m n⟩)

theorem carry_cut (hf : e.Admits f) (g : Op A C) :
    Z.Carry g (X.cut f Y) ↔ Z.Carry g X ∧ Z.Carry (f ◆ g) Y := by
    constructor
    · intro h
      have p := X.approaches.cut Y.approaches hf
      have a := h.mm (p.carry X.approaches .refl (f := 1) (fun n => by
        rw [Program.push_one]; exact inf_le_left))
      rw [one_mm] at a
      exact ⟨a, h.mm (p.carry Y.approaches hf.peers (fun _ =>
        (Program.push_le ..).mpr inf_le_right))⟩
    · rintro ⟨h, k⟩
      obtain ⟨_, p, l, -⟩ := Z.approaches.realize X.approaches h
      obtain ⟨_, q, m, -⟩ := Z.approaches.realize Y.approaches k
      refine Z.approaches.carry (p.cut q hf) h.admits.peers (fun n => le_inf (l n) ?_)
      rw [← Program.push_le, Program.push_push]
      exact m n

theorem leak_cut (hf : e.Admits f) (X : Cloud e A) (Y : Cloud e B) :
    X.leak f Y = e.ratio A B * (vol X - vol (X.cut f Y)) := by
    have p := X.approaches
    have q := Y.approaches
    refine tendsto_nhds_unique_of_eventuallyEq
      ((p.extend q hf).vol.sub q.vol)
      ((p.vol.sub (p.cut q hf).vol).const_mul _) (Filter.Eventually.of_forall fun n => ?_)
    have h := p.ok n
    have k := q.ok n
    dsimp only
    rw [mul_sub, ← e.cash_inj, map_sub, map_sub, vol_ofProg (h.extend k hf), vol_ofProg k,
      vol_ratio hf.peers.fits h, vol_ratio hf.peers.fits (h.cut k hf),
      sub_eq_sub_iff_add_eq_add, add_comm, Program.v_cut_extend (h.pp_mono hf.peers.fits) k.pp]

theorem carry_sum (h : e.Peers A B) (X : Cloud e A) (Y : Cloud e B) :
    X.Carry (inl A B ℂ) (X.sum Y) ∧ Y.Carry (inr A B ℂ) (X.sum Y) ∧
    (X.sum Y).Carry (fst A B ℂ) X ∧ (X.sum Y).Carry (snd A B ℂ) Y := by
    have p := X.approaches
    have q := Y.approaches
    have r := p.sum q
    exact ⟨p.carry r h.left (fun _ => le_sup_left), q.carry r h.right (fun _ => le_sup_right),
      r.carry p h.left.symm (by simp), r.carry q h.right.symm (by simp)⟩

theorem vol_sum (h : e.Peers A B) (X : Cloud e A) (Y : Cloud e B) :
    vol (X.sum Y) = e.ratio A (A + B) * vol X + e.ratio B (A + B) * vol Y := by
    have p := X.approaches
    have q := Y.approaches
    refine tendsto_nhds_unique_of_eventuallyEq (p.sum q).vol
      ((p.vol.const_mul _).add (q.vol.const_mul _)) (Filter.Eventually.of_forall fun n => ?_)
    have l := h.left.fits
    have r := h.right.fits
    dsimp only
    rw [← e.cash_inj, vol_ofProg ((p.ok n).sum (q.ok n)), map_add,
      vol_ratio l (p.ok n), vol_ratio r (q.ok n)]
    exact Program.v_sum ((p.ok n).pp_mono l) ((q.ok n).pp_mono r)

theorem carry_act {u : BasisChange B A} (h : e.Ready u) (X : Cloud e A) :
    X.Carry u.mat (act u X) ∧ (act u X).Carry u.inv X := by
    have p := X.approaches
    exact ⟨p.carry (p.act h) (.change u.symm) (fun _ => le_rfl),
      (p.act h).carry p (.change u) (by simp)⟩

theorem vol_act {u : BasisChange B A} (h : e.Ready u) (X : Cloud e A) :
    vol (act u X) = vol X + e.drift u := by
    have p := X.approaches
    refine tendsto_nhds_unique_of_eventuallyEq (p.act h).vol
      (p.vol.add tendsto_const_nhds) (Filter.Eventually.of_forall fun n => ?_)
    have l := p.ok n
    rw [← sub_eq_iff_eq_add', Env.drift]
    refine (Place.Z.std_cash (p:=e.toPlace)).symm.trans ?_
    rw [map_sub, vol_ofProg (l.change h), vol_ofProg l, u.own, Program.v_change l.pp,
      add_sub_cancel_left]

@[simp] theorem ten_zero_zero : (0 : Cloud e A).ten (0 : Cloud e B) = 0 := by
    exact (Approaches.zero.ten Approaches.zero).eq .zero (by simp)

theorem cut_ten (hf : e.Admits f) (X : Cloud e A) (Y : Cloud e B) (Z : Cloud e C) :
    (X.cut f Y).ten Z = (X.ten Z).cut (f ⍟ (1 : Op C C)) (Y.ten Z) := by
    have p := X.approaches
    have q := Y.approaches
    have r := Z.approaches
    have c : X.Carry f (X.extend f Y) := p.carry (p.extend q hf) hf.peers (fun _ => le_sup_left)
    have d := (c.kron (carry_one.mpr (le_refl Z))).admits
    exact ((p.cut q hf).ten r).eq ((p.ten r).cut (q.ten r) d)
      (fun n => Program.ten_cut (p.ok n).pp.rep (q.ok n).pp.rep (r.ok n).pp.rep f)

variable (X Y Z)

@[simp] theorem vol_ten : vol (X.ten Y) = vol X + vol Y := by
    have p := X.approaches
    have q := Y.approaches
    refine tendsto_nhds_unique_of_eventuallyEq (p.ten q).vol
      (p.vol.add q.vol) (Filter.Eventually.of_forall fun n => ?_)
    have h := p.ok n
    have k := q.ok n
    rw [← e.cash_inj, vol_ofProg (h.ten k), map_add, vol_ofProg h, vol_ofProg k,
      Shape.own_mul, h.nice.v_ten k.nice, Place.weight_own, Place.weight_own]

theorem ten_swap : perm (.swap A B) (X.ten Y) = Y.ten X := by
    have p := X.approaches
    have q := Y.approaches
    exact ((p.ten q).perm _).eq (q.ten p)
      (fun n => Program.ten_swap (p.ok n).pp.rep (q.ok n).pp.rep)

theorem ten_assoc :
    perm (.assoc A B C) ((X.ten Y).ten Z) = X.ten (Y.ten Z) := by
    have p := X.approaches
    have q := Y.approaches
    have r := Z.approaches
    exact (((p.ten q).ten r).perm _).eq (p.ten (q.ten r))
      (fun n => Program.ten_assoc (p.ok n).pp.rep (q.ok n).pp.rep (r.ok n).pp.rep)

theorem ten_unitL : perm (.unitL A) ((0 : Cloud e 1).ten X) = X := by
    have p := X.approaches
    exact ((Approaches.zero.ten p).perm _).eq p (fun n => Program.ten_unitL (p.ok n).pp.rep)

end Cloud
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
