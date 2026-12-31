module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Dip

/-!
Identifying binary obstruction by augmented face quotients on the dip.
The upper kinetic bound matches the spanning argument, even restricting
generators to fixed spectators.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

open Pebble

variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F] [Clear E F]
variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [Banks P]
  {t : Weight} {e : Chair} {B C D S T : Box P} {k : ℕ}
  {W : Box P → Pebble E A} {f : A →ₗ[E.R] F}
  {u : Weight} {V : Box P → Pebble E A} {a b : ℝ} {test : P → P → Prop}

def film (V : Box P → Pebble E A) (e : Chair) (test : P → P → Prop) (D : Box P) :=
  Lens.ofP V (Tagged e D test)

def still (V : Box P → Pebble E A) (e : Chair) (test : P → P → Prop) (D S : Box P) :=
  Lens.ofP V fun B => Out e B S ∧ Tagged e D test B

theorem still_le : (still V e test D S).den ≤ (film V e test D).den :=
  Lens.mono (fun _ => And.right)

theorem tagged_exists (e : Chair) (test : P → P → Prop) (D : Box P) :
    ∃ B, Tagged e D test B := ⟨D, .inl ⟨_,e.hi,false,le_rfl⟩⟩

theorem filmKills : Kills V (film V e test D).proj e D S :=
  fun _ h => Lens.dead_of (Or.inl h)

variable [IsOrderedAddMonoid P]

theorem tag_mono (le : C ≤ D) (h : Tagged e C test B) : Tagged e D test B := by
  rcases h with h|⟨x,y,l,r,s,hi,hj⟩
  · exact .inl (thin_mono le h)
  · exact .inr ⟨x,y,l,r,s,hi.trans (add_le_add (monoBank _ (le _)) le_rfl),
      hj.trans (add_le_add (monoBank _ (le _)) le_rfl)⟩

theorem film_mono (le : C ≤ D) : (film V e test C).den ≤ (film V e test D).den :=
  Lens.mono (fun _ => tag_mono le)

namespace Dip

variable [Clear E A] (g : Dip t W u V e test a b)
include g

theorem film_cavity : (film V e test D).den ≤ (cavity W e D).den := by
  apply Lens.below
  rintro B (h|⟨x,y,l,r,s,hi,hj⟩)
  · exact bot_unique ((send_mono _ (g.sub _)).trans (cavity_dead h).le)
  · apply bot_unique
    apply (send_mono _ (g.hit l r s B)).trans
    have i : Thin e D (cut B e.i x) :=
      ⟨_, e.hi,false, by rwa [cut_at,map_sub,l.own,sub_le_iff_le_add]⟩
    have j : Thin e D (cut B e.j y) :=
      ⟨_, e.hj,false, by rwa [cut_at,map_sub,r.own,sub_le_iff_le_add]⟩
    rw [pane,send_sup,cavity_dead i,cavity_dead j,sup_idem]

variable [Flowing P]

private theorem fee (low : Low t e D) (wide : Wide2 u e D T) (out : Out e T S) :
    rk (send (still V e test D S).proj (V T)) ≤
      rk (send (cavity W e D).proj (V T)) := by
  obtain ⟨C,b,o⟩ := low.heart S
  apply le_trans _ (rk_mono (g.spans cavity_kills low wide out o))
  apply (g.rwV.warm g.fireL g.fireR (g.low low)
    (fun _ ou tag => Lens.dead_of ⟨ou,tag⟩) out).trans
  rw [g.rwW.cavity_area low b.wide o, g.fall.same S,g.fall.di,g.fall.dj,
    add_sub_cancel_right,add_sub_cancel_right,
    max_eq_left (low _ e.hi),max_eq_left (low _ e.hj)]
  exact le_rfl

theorem inj_frame (low : Low t e D) (out : Out e B S)
    {M : Lens E A} (mi : (still V e test D S).den ≤ M.den)
    (mc : M.den ≤ (cavity W e D).den) :
    Set.InjOn (Lens.further mc) (send M.proj (V B)).sub := by
  obtain ⟨T,t,o⟩ := (g.low low).heart S
  have k : Kills V M.proj e D S :=
    fun ou thin => M.dead ((Lens.mem ⟨ou,Or.inl thin⟩).trans mi)
  apply Set.InjOn.mono (sub_le.mpr (g.rwV.onto k t.wide o out))
  rw [← send_rk_eq]
  apply le_antisymm (send_rk_le ..)
  rw [Lens.send_further]
  apply le_trans _ (g.fee low t.wide o)
  rw [← Lens.send_further mi]
  exact send_rk_le ..

theorem film_inj (low : Low t e D) (B : Box P) :
    Set.InjOn (Lens.further (g.film_cavity (D := D))) (send (film V e test D).proj (V B)).sub :=
  g.inj_frame low Out.refl still_le g.film_cavity

/-- Fixed-stage denominator membership certificate. -/
theorem still_mem (low : Low t e D) (out : Out e B S)
    {x} (hx : x ∈ (V B).sub) (h : x ∈ (cavity W e D).den) :
    x ∈ (still V e test D S).den := by
  rw [← Lens.ker,LinearMap.mem_ker] at h ⊢
  exact g.inj_frame low out le_rfl (still_le.trans g.film_cavity)
    ⟨x,hx,rfl⟩ (Submodule.zero_mem _) (by rw [Lens.further_ap,h,map_zero])

theorem film_mem (low : Low t e D)
    {x} (hx : x ∈ (V B).sub) (h : x ∈ (cavity W e D).den) :
    x ∈ (film V e test D).den :=
  still_le (g.still_mem low Out.refl hx h)

theorem snapshot (low : Low t e D) (wide : Wide2 u e D T) (out : Out e T B)
    {x} (hx : x ∈ (W B).sub) :
    ∃ y ∈ (V T).sub, (cavity W e D).proj y = (cavity W e D).proj x :=
  (sub_le.mpr (g.spans cavity_kills low wide out Out.refl)) ⟨x,hx,rfl⟩

end Dip
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
