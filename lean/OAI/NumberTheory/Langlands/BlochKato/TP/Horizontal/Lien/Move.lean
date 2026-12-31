module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Lien
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Liens for slots

Horizontal comparison core, TP.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio DC Function

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

variable {F G : Fabric R D} {K : Set D} {s t u v r : D}
open Fabric

namespace Lien

variable {st : s ≤ t} {x : F.slot K t} {a : (F.slot K s).H 1}

lemma res (h : Lien (F.up K st) x a) {L} (i : K ⊆ L) :
    Lien (F.up L st) ((F.res i t).f x) ((F.res i s).H 1 a) :=
  h.map _ _ (fun _ => (F.res_up i st _).symm)

lemma widen (h : Lien (F.up K st) x a) (tu : t ≤ u) :
    Lien (F.up K (st.trans tu)) ((F.up K tu).f x) a :=
  h.after (F.up K tu) (fun _ => (F.up_up K st tu _).symm)

lemma shorten (h : Lien (F.up K st) x a) (su : s ≤ u) (ut : u ≤ t) :
    Lien (F.up K ut) x ((F.up K su).H 1 a) :=
  h.pay (F.up K su) (F.up_up K su ut)

/-- Move both ends by one operator. -/
lemma move (h : Lien (F.up K st) x a) (g : Op F G K r)
    (su : s+r ≤ u) (tv : t+r ≤ v) (uv : u ≤ v) :
    Lien (G.up K uv) ((g.map tv).f x) ((g.map su).H 1 a) := by
  refine h.map _ _ fun y => ?_
  rw [g.post_apply, g.pre_apply]

/-- Pay earlier end with a relay, leaving later end unchanged:
we need the full fare to fit between the two ends. -/
lemma relay (h : Lien (F.up K st) x a) {g : Op F F K r} {fare} (rel : g.Relay fare)
    (su : s+r ≤ u) (ut : u ≤ t) (fits : s+fare ≤ t) :
    Lien (F.up K ut) x ((g.map su).H 1 a) := by
  refine h.pay _ fun z => ?_
  exact congrArg (fun f => f.f z) (rel.post su ut fits)

lemma goes (h : Lien (F.up K st) x a) {p} (g : F.Goes G p) :
    Lien (G.up K st) ((g.map K t).f x) ((g.map K s).H 1 a) :=
  h.map _ _ (fun _ => (g.map_up K st _).symm)

end Lien

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
