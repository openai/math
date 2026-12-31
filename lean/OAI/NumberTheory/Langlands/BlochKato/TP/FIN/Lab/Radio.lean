module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Turn
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Install

/-!
# Period comparison on a paid edge

The two rotors from the atlas supply a Radio; this is the interface needed
for using these rotors with ordinary and wing movements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Kit p ι}
variable (K)
variable (d : Panel p) (W : K.Wing)
variable {V : Type} [AddCommGroup V] (m : Mesh (Torch p) V)

open Scope Filter

variable {K}

structure Radio where
  kit : Rotor ι V
  over : Rotor K.Wide V
  link : (d.display K).Link m kit
  over_link : (d.display W.over).Link m over
  count : kit.N = over.N
  upper : ∀ v, pad (kit.C v) = over.C (pad v)
  approx : ∀ a, ∀ᶠ n in atTop, (d.display W.over).Approx m over (d.sheet W n) a

namespace Radio

variable {d W m} (R : Radio d W m)

abbrev Clear := (d.display K).Clear m R.kit
abbrev Clear' := (d.display W.over).Clear m R.over

lemma pad_clear {u v} (e : R.Clear u v) : R.Clear' (pad u) (pad v) := by
  unfold Clear' Scope.Clear
  rw [← pad_col, ← R.upper,← R.count]
  exact congrArg _ e

variable {k : ℕ} (P : d.Split W k) (t : K.Pos → V)


variable {P t}

lemma obs (h : W.Sound.{0}) {w b} (e : R.Clear' (P.spin m.y t) w)
    (eqn : pad b = (d.display W.over).up m.x (P.spin m.x t) - w) :
    b ∈ (d.display K).obs m :=
  d.obs_of_pad h m (by
    have g := d.good h.upper.toBasic h.upper.toDecodes
    rw [eqn]
    exact sub_mem (g.root_obs m (P.spin_kernel _ t))
      (R.over_link.leaf_obs g e (P.spin_kernel _ t)))

lemma limit_paid (h : W.Sound.{0})
    (inj : ∀ n : ℕ, Function.Injective (m.x (Panel.depth p ^ n)))
    {w} (e : R.Clear' (P.spin m.y t) w)
    {u v o : ℕ → ι → V}
    (tx : ∀ n, P.Turn m.x t n (u n)) (ty : ∀ n, P.Turn m.y t n (v n))
    (move : ∀ n, R.Clear (v n) (o n))
    (a : ℕ) :
    ∀ᶠ n in atTop,
      pad (o n - (d.display K).up m.x (u n)) -
        ((d.display W.over).up m.x (P.spin m.x t) - w) ∈
        ran (col (m.x (Panel.depth p ^ a))) := by
  let s := d.display W.over
  have later : ∀ᶠ n in atTop, s.Approx m R.over (d.sheet W (k+n)) (R.over.N+a) := by
    obtain ⟨n₀,hn⟩ := eventually_atTop.mp (R.approx (R.over.N+a))
    filter_upwards [eventually_ge_atTop n₀] with n le
    exact hn _ (by omega)
  filter_upwards [later] with n ok
  have ap := ok t
  have c : s.Clear m R.over (pad (v n)) (pad (o n)) := R.pad_clear (move n)
  change s.Clear .. at e
  rw [tx n,ty n,map_add,← e,← c,← map_add,← map_sub,pow_add] at ap
  obtain ⟨z,r⟩ := ap
  have small : w + pad (o n) - s.up m.x (P.spin m.x t + pad (u n)) ∈
      ran (col (m.x (s.z ^ a))) :=
    ⟨z,col_inj (inj R.over.N) (by rw [← col_mul]; exact r)⟩
  have mat : s.up m.x (pad (u n)) = pad ((d.display K).up m.x (u n)) :=
    ((d.up_tri h).pad_mv ..).symm
  rw [map_add,mat] at small
  convert small using 1
  · rfl
  rw [map_sub]
  dsimp only [s]
  abel

end Radio

section descent

variable {L D : Type} [CommRing L] [AddCommGroup D] {x : Act L D} {y : Act L V}
variable {f : D →+ V} {z : L} {I J : Type}

lemma Pay.limit (pf : Pay z x y f)
    (sep : ∀ v, (∀ n : ℕ, v ∈ ran (y (z^n))) → v = 0)
    (b : I ⊕ J → V) (u : ℕ → I → D)
    (near : ∀ k : ℕ, ∀ᶠ n in atTop,
      pad (col f (u n)) - b ∈ ran (col (y (z^k)))) :
    ∃ v, pad (col f v) = b ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, u n - v ∈ ran (col (x (z^k))) := by
  obtain ⟨M,deep⟩ := pf.deep
  have zero (j) : b (.inr j) = 0 := by
    apply sep
    intro k
    obtain ⟨n,h⟩ := (near k).exists
    have := neg_mem (col_range.mp h (.inr j))
    rwa [Pi.sub_apply,pad_right,zero_sub,neg_neg] at this
  have inl (i) : b (.inl i) ∈ ran f := by
    obtain ⟨n,h⟩ := (near M).exists
    have := sub_mem (mem_ran f (u n i)) (deep (col_range.mp h (.inl i)))
    rwa [Pi.sub_apply,pad_left,col_apply,sub_sub_cancel] at this
  choose v e using fun i => AddMonoidHom.mem_range.mp (inl i)
  refine ⟨v,funext ?_,fun k => ?_⟩
  · rintro (i|j)
    · exact e i
    · exact (zero j).symm
  · filter_upwards [near (k+M)] with n h
    apply col_range.mpr
    intro i
    obtain ⟨a,ea⟩ := col_range.mp h (.inl i)
    obtain ⟨c,ec⟩ := deep (mem_ran _ a)
    exact ⟨c,pf.inj (by rw [pf.sync,ec,← act_mul,← pow_add,ea,Pi.sub_apply,
      pad_left,Pi.sub_apply,map_sub,e]; rfl)⟩

end descent

lemma limit_fast {x : Act (Torch p) V} {I : Type} {u : ℕ → I → V}
    (near : ∀ k : ℕ, ∀ᶠ n in atTop, u n ∈ ran (col (x (Panel.depth p^k))))
    (k : ℕ) :
    ∀ᶠ n in atTop, u n ∈ ran (col (x (d.fast^k))) := by
  obtain ⟨M,h⟩ := d.fast_hi
  filter_upwards [near (M*k)] with n g
  rw [pow_mul] at g
  exact ran_le (x.stack _) (pow_dvd_pow_of_dvd h k) g

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
