module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Pane
public import OAI.NumberTheory.Langlands.RankPP.Window.WindowRestr

/-!
# Restriction of strata
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal

variable {S T U V : RankPP Mat}
variable (f : S.Hom T) (hf : ∀ {a} (p : S.pred a), T.len (f p) = S.len p)
variable (g : U.Hom V) (hg : ∀ {a} (p : U.pred a), V.len (g p) = U.len p)

namespace Layer

@[instance_reducible]
def restr (L : Layer T) (f : S.Hom T) (hf : ∀ {a} (p : S.pred a), T.len (f p) = S.len p) :
    Layer S where
  atDepth d := (L d).restr f hf
  lift := L.lift
  lift_gap := L.lift_gap
  lift_mid := L.lift_mid
  lift_sp t h _ p := L.lift_sp t h (f p)
  lift_map := L.lift_map
  lift_id := L.lift_id
  lift_seq := L.lift_seq
  lift_ends := L.lift_ends

@[simp] theorem restr_apply (L : Layer T) (d) : L.restr f hf d = (L d).restr f hf := rfl

@[instance_reducible]
def Hom.restr {K : Layer T} {L : Layer V} (F : K.Hom L) :
    (K.restr f hf).Hom (L.restr g hg) where
  onDepth := F.onDepth
  map_lift := F.map_lift

end Layer

namespace Pane
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

@[instance_reducible]
def restr (P : Pane G T) (f : S.Hom T) (hf : ∀ {a} (p : S.pred a), T.len (f p) = S.len p) :
    Pane G S where
  atBin b := (P b).restr f hf
  scale := P.scale
  complete := P.complete
  res h := (P.res h).restr f hf f hf
  res_sp h d _ p := P.res_sp h d (f p)
  res_refl := P.res_refl
  res_trans := P.res_trans
  len_sum := P.len_sum

@[simp] theorem restr_apply (P : Pane G T) (b) : P.restr f hf b = (P b).restr f hf := rfl

theorem Compat.restr {P : Pane G T} {Q : Pane G V} {r : T.Hom V} (h : P.Compat Q r)
    {s : S.Hom U} (he : ∀ {a} (p : S.pred a), r (f p) = g (s p)) :
    (P.restr f hf).Compat (Q.restr g hg) s := by
  obtain ⟨F, hF, hL, hR⟩ := h
  refine ⟨fun b => (F b).restr f hf g hg, ?_, hL, hR⟩
  intro b d a p
  exact (hF _ _ _).trans (congrArg _ (he p))

theorem Compat.window {P : Pane G S} {Q : Pane G T} {f : S.Hom T} (h : P.Compat Q f)
    (b d) : (P b d).Compat (Q b d) f := by
  obtain ⟨F, hF, hL, _⟩ := h
  exact ⟨F b d, hL b d, hF b d⟩

end Pane
end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
