module

public import OAI.NumberTheory.Langlands.AG.MiniEtaleBase
public import OAI.NumberTheory.Langlands.AG.MiniEtale.MiniEtaleCap
public import OAI.NumberTheory.Langlands.AG.Cup.Tether.TetherComp

/-!
# Using the étale tether with chartwise étale maps
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

open Cup

namespace MiniEtale

variable {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}
variable [ChartDimAPI k] [MiniEtaleAPI k]

lemma room (hf : MiniEtale f) (hx : Charted X) (hy : Charted Y) :
    Tether.Room f 0 where
  charted s hz := hx.pullback hz hy s
  dim s hz hd := by
    rw [sub_zero]
    exact (hf.base hx hy hz s).dimLE (hx.pullback hz hy s) hz hd

variable [BM (Space k)] [Biv (Space k)] [ChartChow k] [ECyAPI k]

lemma tether (hf : MiniEtale f) (hx : Charted X) (hy : Charted Y) :
    (Tether.etale f).Valid 0 where
  rule s t ha ha' hb hb' := by
    have hu := hf.base hx hy ha s
    have hv := hu.base ha' ha hb t
    constructor
    · intro n n' _ _ _ _ hn hj z
      obtain rfl := sub_eq_zero.mp hn
      rw [Tether.app_etale,Tether.app_etale,hu.pull_push hv hj t]
    · intro n n' _ _ hn hj z
      obtain rfl := sub_eq_zero.mp hn
      have hj' := ChartedAPI.etale_base hj t.flip
      rw [Tether.app_etale,Tether.app_etale, ← pull_comp (.of_etale hj') hu,
        ← pull_comp hv (.of_etale hj), t.w]
    · intro n n' m m' _ _ hd _ hn hm hj γ hγ z
      obtain rfl := sub_eq_zero.mp hn
      obtain rfl := sub_eq_zero.mp hm
      rw [Tether.app_etale,Tether.app_etale,hu.pull_cap hv ha hb ha' hb' hj hd hγ t.flip]

end MiniEtale
end OAI.NumberTheory.Langlands.AG
