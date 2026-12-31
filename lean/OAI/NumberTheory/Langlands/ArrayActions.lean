module

public import OAI.NumberTheory.Langlands.AbelArray
public import OAI.NumberTheory.Langlands.ArrayBlocks
public import OAI.NumberTheory.Langlands.RankHom.NormalizedMap

/-!
# Wiring scores

Raises the unary block equivariance lemmas from cuts. We also give
conveniences for rewrites at score level. For general law/algebraic
rewrites, unfold once and use the `RankHom.mapScore` API; e.g.

* `simp [Score.tile]` rewrites the law of a tile.
* `h.mapScore _` transports h : F.L2 to any unary construction (may
  require explicit argument such as `(Sb.tileHom E e)`).
* `rw [Score.tile, RankHom.mapScore_add, ← Score.tile, ← Score.tile]`.

For wiring, use `ext_tuple`/`ext_tuple₂` here followed by simp.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K L M N : Type*} [Finite I] [Finite J] [Finite K] [Finite L] [Finite M] [Finite N]

namespace Score

theorem ext_tuple {X : I → C} {F G : Score (Sb (bipro X))}
    (h : ∀ t x, tuple x ∈ F.ge t ↔ tuple x ∈ G.ge t) : F = G :=
  Score.ext (funext fun t => Sb.ext_tuple (h t))

theorem ext_tuple₂ {A : I → Type*} [∀ i, Finite (A i)] {X : ∀ i, A i → C}
    {F G : Score (Sb (bipro fun i => bipro (X i)))}
    (h : ∀ t (x : ∀ i j, El (X i j)),
      tuple (fun i => tuple (x i)) ∈ F.ge t ↔ tuple (fun i => tuple (x i)) ∈ G.ge t) :
    F = G := Score.ext (funext fun t => Sb.ext_tuple₂ (h t))

theorem ext_array {F G : Score (Sb (copies I E))}
    (h : ∀ t (x : I → El E), tuple x ∈ F.ge t ↔ tuple x ∈ G.ge t) : F = G :=
  ext_tuple h

theorem ext_array₂ {F G : Score (Sb (copies I (copies J E)))}
    (h : ∀ t (x : I → J → El E),
      tuple (fun i => tuple (x i)) ∈ F.ge t ↔ tuple (fun i => tuple (x i)) ∈ G.ge t) :
    F = G :=
  ext_tuple₂ h

variable (F G : Score (Sb (copies I E)))

@[simp] theorem reindex_refl : F.reindex (Equiv.refl I) = F := by
  apply ext_array
  simp

theorem reindex_trans (e : I ≃ J) (d : J ≃ K) :
    F.reindex (e.trans d) = (F.reindex e).reindex d := by
  apply ext_array
  simp

theorem tile_eq (e : J ≃ K × I) : F.tile e = (F.replicate K).reindex e.symm :=
  Score.ext (funext fun _ => Sb.tile_eq ..)

theorem reindex_tile (e : J ≃ K × I) (d : J ≃ L) :
    (F.tile e).reindex d = F.tile (d.symm.trans e) :=
  Score.ext (funext fun _ => Sb.reindex_tile ..)

theorem tile_tile (e : J ≃ K × I) (d : L ≃ M × J) :
    (F.tile e).tile d = F.tile (d.trans (((Equiv.refl M).prodCongr e).trans
      (Equiv.prodAssoc _ _ _).symm)) := by
  apply ext_array
  simp

theorem tile_congr (e : J ≃ K × I) (d : J ≃ L × I) (a : K ≃ L)
    (h : ∀ k i, e.symm (k,i) = d.symm (a k,i)) :
    F.tile e = F.tile d := by
  apply ext_array
  intro t x
  simp only [ge_tile, Sb.mem_tile, h]
  symm
  exact a.surjective.forall

@[simp] theorem group_tile (e : J ≃ K × I) : (F.tile e).group e = F.diag K :=
  Score.ext (funext fun _ => Sb.group_tile ..)

theorem ungroup_group (e : I ≃ J × K) :
    (copies.packProd E e).score (F.group e) = F :=
  Score.ext (funext fun _ => Sb.ungroup_group ..)

theorem group_injective (e : I ≃ J × K) :
    Function.Injective (fun F : Score (Sb (copies I E)) => F.group e) :=
  Function.LeftInverse.injective (fun F => ungroup_group F e)

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem nd2_reindex (e : I ≃ J) : (F.reindex e).nd2 (G.reindex e) = F.nd2 G := by
  simp [reindex]

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem nd2_group (e : I ≃ J × K) : (F.group e).nd2 (G.group e) = F.nd2 G := by
  simp [group]

@[simp] theorem nd2_tile [Nonempty K] (e : J ≃ K × I) :
    (F.tile e).nd2 (G.tile e) = F.nd2 G :=
  (Sb.tileHom E e).nd2_mapScore (by simp) ..

@[simp] theorem nd2_replicate [Nonempty K] :
    (F.replicate K).nd2 (G.replicate K) = F.nd2 G :=
  nd2_tile _ _ (Equiv.refl _)

theorem tile_add (e : J ≃ K × I) : (F + G).tile e = F.tile e + G.tile e :=
  (Sb.tileHom E e).mapScore_add ..

theorem tile_scale (e : J ≃ K × I) (a : ℝ) : (F.scale a).tile e = (F.tile e).scale a :=
  (Sb.tileHom E e).mapScore_scale ..

end Score

namespace MatIso

variable [QLinear C] (g : MatIso I J)

theorem pull_act (e : K ≃ I) (d : L ≃ J) (F : Score (Sb (copies K E))) :
    (g.pull e d).act F = (g.act (F.reindex e)).reindex d.symm :=
  Score.ext (funext fun _ => g.pull_onCut ..)

@[simp] theorem act_diag (F : Score (Sb E)) : g.act (F.diag I) = F.diag J :=
  Score.ext (funext fun _ => g.onCut_prodPi_const _)

theorem group_kronecker_act
    (e : L ≃ I × K) (d : M ≃ J × K) (F : Score (Sb (copies L E))) :
    (((g.kronecker (refl K)).pull e d).act F).group d = g.act (F.group e) :=
  Score.ext (funext fun _ => g.group_kronecker_onCut ..)

theorem kronecker_act_tile (h : MatIso K L)
    (F : Score (Sb (copies K E))) (e : M ≃ I × K) (d : N ≃ J × L) :
    ((g.kronecker h).pull e d).act (F.tile e) = (h.act F).tile d :=
  Score.ext (funext fun _ => g.kronecker_onCut_tile ..)

theorem kronecker_act_replicate (h : MatIso K L)
    (F : Score (Sb (copies K E))) :
    (g.kronecker h).act (F.replicate I) = (h.act F).replicate J :=
  Score.ext (funext fun _ => g.kronecker_onCut_replicate ..)

variable (F G : Score (Sb (copies I E)))

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem nd2_act : (g.act F).nd2 (g.act G) = F.nd2 G := by simp [act]

theorem act_add : g.act (F + G) = g.act F + g.act G := by simp [act]

theorem act_scale (a : ℝ) : g.act (F.scale a) = (g.act F).scale a := by simp [act]

@[simp] theorem switch_act : (g.act F).switch = F.switch := by
  let e := Equiv.prodComm I I
  let d := Equiv.prodComm J J
  have h : (g.kronecker g).pull e d = g.kronecker g := by
    ext
    simp [e, d, mul_comm]
  rw [Score.switch, Score.switch, ← kronecker_act_replicate g g F,
    ← kronecker_act_tile g g F e d, h, nd2_act]

end OAI.NumberTheory.Langlands.MatIso
