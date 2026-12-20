module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Variation.Anchor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Expanding variation networks by a spectator pencil

Abstractly assume goodness and Hom extension, as well as flatness
of the spectator values. This gives a new network on the union support.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.RankVar

open Sheet

variable {T : Tower} {C : Sheet} [C.Tensor]
  {S : Finset ℕ} {D : Set (HMat ℕ)} {ℓ : C.LocLen}

abbrev domain (S : Finset ℕ) (D : Set (HMat ℕ)) (X : Pen T C) :=
  Pen.hull (S ∪ X.supp) (Pen.boxDom D X.dom)

/-- The conditions for an expanded map. -/
structure Expands (S : Finset ℕ) (D : Set (HMat ℕ)) (X : Pen T C)
    (F G : Pen T C) (a a' : HMat ℕ → C.Arr) : Prop extends
    (F.prod X).HomOn (G.prod X) a' (domain S D X) where
  eq {u v} : u ∈ D → v ∈ X.dom → a' (u+v) = a u * (X.obj v).id

def expMap (S : Finset ℕ) (D : Set (HMat ℕ)) (X F G : Pen T C) (a : HMat ℕ → C.Arr) :
    HMat ℕ → C.Arr :=
  let : Nonempty C.Arr := ⟨1⟩
  Classical.epsilon (Expands S D X F G a)

/-- A spectator pencil with sufficient expansion properties. -/
structure Expansion [C.Linear KB] (ℓ : C.LocLen) (S : Finset ℕ)
    (D : Set (HMat ℕ)) (X : Pen T C) : Prop where
  color {i} : i ∈ X.supp → color i = .E
  disjoint : Disjoint S X.supp
  fine : X.Fine
  flat : X.All Ob.Flat
  joint {F : Pen T C} : Good ℓ S D F → (F.prod X).Joint F X
  sound {F : Pen T C} : Good ℓ S D F → (F.prod X).Sound (fun Y => ℓ.Local Y.full)
  extension {F G : Pen T C} {a} :
    Good ℓ S D F → Good ℓ S D G → F.HomOn G a D → ∃ a', Expands S D X F G a a'

variable {I : Type*} {E : Type*}

def Net.expand (N : Net T C I E) (X : Pen T C) : Net T C I E where
  S := N.S ∪ X.supp
  D := domain N.S N.D X
  src := N.src.prod X
  tgt := N.tgt.prod X
  node e := (N.node e).prod X
  aux := N.aux.prod X
  f i := expMap N.S N.D X N.src N.tgt (N.f i)
  q e := expMap N.S N.D X N.src (N.node e) (N.q e)
  r := expMap N.S N.D X N.aux N.src N.r
  sep i := expMap N.S N.D X N.aux N.src (N.sep i)

variable [C.Linear KB] {X : Pen T C}

namespace Expansion

variable (hx : Expansion ℓ S D X) {F G : Pen T C}
include hx

theorem good (hf : Good ℓ S D F) :
    Good ℓ (S ∪ X.supp) (domain S D X) (F.prod X) :=
  ⟨hx.sound hf, by simp [hf.supp], by rw [Pen.prod_dom, hf.dom, hf.supp]⟩

theorem obj (hf : Good ℓ S D F) {u v} (hu : u ∈ D) (hv : v ∈ X.dom) :
    (F.prod X).obj (u+v) = F.obj u * X.obj v :=
  (hx.joint hf).obj (by rwa [hf.dom]) hv

theorem exp (hf : Good ℓ S D F) (hg : Good ℓ S D G) {a}
    (ha : F.HomOn G a D) : Expands S D X F G a (expMap S D X F G a) :=
  Classical.epsilon_spec (hx.extension hf hg ha)

theorem mem (hf : Good ℓ S D F) {u v} (hu : u ∈ D) (hv : v ∈ X.dom) :
    u + v ∈ domain S D X :=
  (hx.good hf).dom ▸ (hx.joint hf).mem (by rwa [hf.dom]) hv

end Expansion

namespace Net.Valid

variable {N : Net T C I E} {σ} (h : N.Valid ℓ σ) (hx : Expansion ℓ N.S N.D X)
  {u v : HMat ℕ}
include h hx

theorem f_expands (i) :
    Expands N.S N.D X N.src N.tgt (N.f i) ((N.expand X).f i) :=
  hx.exp h.src h.tgt (h.f i)

theorem q_expands (e) :
    Expands N.S N.D X N.src (N.node e) (N.q e) ((N.expand X).q e) :=
  hx.exp h.src (h.node e) (h.q e)

theorem r_expands :
    Expands N.S N.D X N.aux N.src N.r (N.expand X).r :=
  hx.exp h.aux h.src h.r

theorem sep_expands (i) :
    Expands N.S N.D X N.aux N.src (N.sep i) ((N.expand X).sep i) :=
  hx.exp h.aux h.src (h.sep i)

private theorem frame_exp :
    (N.expand X).Frame ℓ where
  color hi := (Finset.mem_union.mp hi).elim h.color hx.color
  src := hx.good h.src
  tgt := hx.good h.tgt
  node e := hx.good (h.node e)
  aux := hx.good h.aux
  f i := (h.f_expands hx i).toHomOn
  q e := (h.q_expands hx e).toHomOn
  r := (h.r_expands hx).toHomOn
  sep i := (h.sep_expands hx i).toHomOn

private theorem epis_exp (hu : u ∈ N.D) (hv : v ∈ X.dom) :
    (N.expand X).Epis (u + v) where
  q e := by rw [(h.q_expands hx e).eq hu hv]; exact (hx.flat hv).epi_mul_id (h.epi_q hu e)
  r := by rw [(h.r_expands hx).eq hu hv]; exact (hx.flat hv).epi_mul_id (h.epi_r hu)

variable [C.Reg] [C.Rectangle]

private theorem anchor_exp (hu : u ∈ N.D) (hv : v ∈ X.dom) :
    (N.expand X).Anchor σ (u+v) where
  on_diag i := by
    have hs := ((h.f i).on hu).src
    rw [(h.f_expands hx i).eq hu hv, (h.sep_expands hx i).eq hu hv, (h.r_expands hx).eq hu hv,
      ← Arr.comp_mul_comp (((h.sep i).on hu).tgt.trans hs.symm) rfl,
      ← Arr.comp_mul_comp ((h.r.on hu).tgt.trans hs.symm) rfl, h.on_diag hu]
  off_diag {i j} hij := by
    have ht := ((h.sep j).on hu).tgt.trans ((h.f i).on hu).src.symm
    rw [(h.f_expands hx i).eq hu hv, (h.sep_expands hx j).eq hu hv,
      ← Arr.comp_mul_comp ht rfl, h.off_diag hu hij]
    simp [expand, hx.obj h.aux hu hv, hx.obj h.tgt hu hv]
  factor {i e} he := by
    rw [(h.f_expands hx i).eq hu hv, (h.q_expands hx e).eq hu hv,
      (hx.flat hv).ker_mul_id, (hx.flat hv).ker_mul_id]
    exact mul_le_mul_left (h.factor he hu) _

theorem expanded [T.Laws] [Pen.Laws] : (N.expand X).Valid ℓ σ := by
  obtain ⟨u,hu⟩ := h.src.nonempty'
  obtain ⟨v,hv⟩ := hx.fine.nonempty
  apply (h.frame_exp hx).valid _ (hx.mem h.src hu hv) (h.anchor_exp hx hu hv)
  rintro d ⟨-, w, ⟨u,hu,v,hv,rfl⟩, hle⟩
  exact ⟨_,hx.mem h.src hu hv,hle,h.epis_exp hx hu hv⟩

end Net.Valid
end OAI.NumberTheory.BSD.RADCOM.RankVar
