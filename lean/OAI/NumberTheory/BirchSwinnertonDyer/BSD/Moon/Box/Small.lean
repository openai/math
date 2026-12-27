module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethDNoeth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Adic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactProper
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Show.Open
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Chow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.LisseDNoeth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Factor

/-! Constructibility for compact pushforward: proof. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Moon.Box

variable {X Y : Land} {p : Nat.Primes} {f : X ⟶ Y} {A : Box X}

public theorem DNoeth.R_proper (a : DNoeth A) (ha : Primary p A) (v : Y.Inv p) (hf : Proper f) :
    DNoeth (R f A) := by
  refine proper_elim (fun _ Y f => Y.Inv p → ∀ A, Primary p A → DNoeth A → DNoeth (R f A))
    ?_ ?_ ?_ ?_ hf v A ha a
  · intro _ _ _ h _ _ _ b; exact b.R h
  · intro _ _ _ h v _ hB b
    exact dNoeth_R_ruler v h hB b
  · intro _ _ _ f g _ _ cf cg v _ hB b
    exact (dNoeth_iso (rcomp f g _)).mp (cg v _ (Show.good_rt f hB) (cf (v.pull g) _ hB b))
  · intro _ _ _ _ _ f i k q _ hi hk hq hj e _ cqf cif v _ hB b
    obtain ⟨_, _, _, s⟩ := Show.refined_triangle hi hk hq hj e (pbc (v.pull f) hq) hB
    exact (s.rm f).dNoeth
      ((dNoeth_iso (rcomp q f _)).mpr
        (cqf v _ (Show.good_lt hk.et (hB.pull _)) ((b.pull _).left hk.et)))
      ((dNoeth_iso (rcomp i f _)).mpr
        (cif v _ (hB.pull i) (b.pull i)))

public theorem DNoeth.K (a : DNoeth A) (ha : Primary p A) (v : Y.Inv p) (hf : Compact f) :
    DNoeth (K! f A) :=
  (a.left _).R_proper (Show.good_lt _ ha) v ((kChoice f).hq hf)

public theorem adic_k_impl (a : Adic p A) (v : Y.Inv p) (hf : Compact f) :
    Adic p (K! f A) := by
  have h := a.primary
  obtain ⟨_, _, _, s⟩ := ((deg_id A).nsmul p.val).triangle
  have t := s.km f
  rw [map_nsmul, km_id] at t
  rw [t.mod_adic_iff t.dg t.dh (h.K f)]
  exact ((s.mod_adic_iff s.dg s.dh h).mp a).K (s.primary_right h h) v hf

public theorem adic_r_impl (a : Adic p A) (v : Y.Inv p) (hf : Proper f) :
    Adic p (R f A) :=
  (adic_iso ((K_proper v hf).go a.primary)).mp (adic_k_impl a v hf.compact)

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
