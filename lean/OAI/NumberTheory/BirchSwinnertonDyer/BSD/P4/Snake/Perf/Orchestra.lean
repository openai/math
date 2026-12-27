module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Perf.Player
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Compose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAddMatch

/-!
# Six voices in concert

An `Orchestra` specifies players (coefficient realizations with phases) on each
of the six voices, four exterior products on coefficients and an associator,
compatibly with the underlying products on the integral stations.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.Snake

set_option maxHeartbeats 30000

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log (Budget)

variable {C : Context} {T : Theme} {I J : Type}
variable {v : I → ℝ} {u : J → ℝ}
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}


namespace Perf
open WX.Limb
variable (X : Perf C T v u) (d : Duet)

abbrev L : (X.W d.out).Limb := (d.split T).limbL (X.zone _) u
abbrev R : (X.W d.out).Limb := (d.split T).limbR (X.zone _) u

lemma apart : (X.L d).Apart (X.R d) := (d.split T).apart _ _

abbrev tensor : BiAdd (X.W d.left).vp (X.W d.right).vp (X.W d.out).vp :=
  (X.apart d).tensor

abbrev assoc : (X.tensor .ba).Assoc (X.tensor .al) (X.tensor .bal) (X.tensor .bal') :=
  Log.VP.assoc _ _ _ _

lemma link_pole_L (i : (X.W d.left).I) (a) :
    (X.link d).lin₁ ((X.W d.left).pole i a) = (X.W d.out).pole ((X.L d).e i) a :=
  (X.L d).step.tm_pole i a

lemma link_stride_L (l : Live (d.left.axes T) e) (a b) :
    (X.link d).lin₁ (X.stride d.left l a b) =
      X.stride d.out (l.mono (d.left_out T)) a b := by
  rw [stride,map_sub,X.link_pole_L,X.link_pole_L]; rfl

lemma link_step_L (l : Live (d.left.axes T) e) :
    (X.link d).lin₁ (X.step d.left l) =
      X.step d.out (l.mono (d.left_out T)) :=
  X.link_stride_L ..

lemma link_fuel_L (l : Live (d.left.axes T) e) :
    (X.link d).lin₁ (X.fuel d.left l) =
      X.fuel d.out (l.mono (d.left_out T)) :=
  X.link_pole_L ..

lemma link_price_L (l : Live (d.left.axes T) e) :
    (X.link d).lin₁ (X.price d.left l) =
      X.price d.out (l.mono (d.left_out T)) :=
  X.link_pole_L ..

lemma link_gratuity_L (l : Live (d.left.axes T) e) :
    (X.link d).lin₁ (X.gratuity d.left l) =
      X.gratuity d.out (l.mono (d.left_out T)) :=
  X.link_pole_L ..

lemma cut_L (l : Live (d.left.axes T) e) :
    (X.L d).step.tm.cut (X.cut (d.left.axes T) e) = X.cut (d.out.axes T) e := by
  apply Subtype.ext
  exact (X.amp_left d _).trans (congrArg _ (crop_cut T l.tail l.head))

lemma cuts_L {F} (l : Lit (d.left.axes T) F) :
    (X.cuts (d.left.axes T) F).map (X.L d).step.tm.cut = X.cuts (d.out.axes T) F := by
  unfold cuts
  rw [List.map_map]
  exact List.map_congr_left (fun _ h => X.cut_L d (l _ h))

lemma link_pole_R (i : (X.W d.right).I) (a) :
    (X.link d).lin₂ ((X.W d.right).pole i a) = (X.W d.out).pole ((X.R d).e i) a :=
  (X.R d).step.tm_pole i a

lemma link_stride_R (l : Live (d.right.axes T) e) (a b) :
    (X.link d).lin₂ (X.stride d.right l a b) =
      X.stride d.out (l.mono (d.right_out T)) a b := by
  rw [stride,map_sub,X.link_pole_R,X.link_pole_R]; rfl

lemma link_step_R (l : Live (d.right.axes T) e) :
    (X.link d).lin₂ (X.step d.right l) =
      X.step d.out (l.mono (d.right_out T)) :=
  X.link_stride_R ..

lemma link_fuel_R (l : Live (d.right.axes T) e) :
    (X.link d).lin₂ (X.fuel d.right l) =
      X.fuel d.out (l.mono (d.right_out T)) :=
  X.link_pole_R ..

lemma link_price_R (l : Live (d.right.axes T) e) :
    (X.link d).lin₂ (X.price d.right l) =
      X.price d.out (l.mono (d.right_out T)) :=
  X.link_pole_R ..

lemma link_gratuity_R (l : Live (d.right.axes T) e) :
    (X.link d).lin₂ (X.gratuity d.right l) =
      X.gratuity d.out (l.mono (d.right_out T)) :=
  X.link_pole_R ..

lemma cut_R (l : Live (d.right.axes T) e) :
    (X.R d).step.tm.cut (X.cut (d.right.axes T) e) = X.cut (d.out.axes T) e := by
  apply Subtype.ext
  exact (X.amp_right d _).trans (congrArg _ (crop_cut T l.tail l.head))

lemma cuts_R {F} (l : Lit (d.right.axes T) F) :
    (X.cuts (d.right.axes T) F).map (X.R d).step.tm.cut = X.cuts (d.out.axes T) F := by
  unfold cuts
  rw [List.map_map]
  exact List.map_congr_left (fun _ h => X.cut_R d (l _ h))

/-- Weft on a split. -/
abbrev Lace : (J → Wrd (X.W d.left).I) → (J → Wrd (X.W d.right).I) →
    (J → Wrd (X.W d.out).I) → Type _ := Weft (X.L d) (X.R d)

section
variable {d}
variable {a : J → Wrd (X.W d.left).I} {b : J → Wrd (X.W d.right).I}
variable {c : J → Wrd (X.W d.out).I}
variable {F : List (Edge ℝ)}


/-- Quotient-weft on split slots. -/
abbrev laceL (w : X.Lace d a b c) (l : Lit (d.left.axes T) F) (f : Forest F) :
    QWeft (X.L d) (X.R d) (.clear _)
      ⟨a,X.cuts _ F⟩ ⟨b,[]⟩ ⟨c,X.cuts _ F⟩ where
  toWeft := w
  left_blank := ⟨w.left, (X.solid d.left w.left f).reg⟩
  right_blank := .nil w.right _
  final_blank := ⟨w.final, (X.solid d.out w.final f).reg⟩
  cuts _ := by simp only [X.cuts_L d l, List.map_nil, List.not_mem_nil, or_false]

abbrev edgeL (w : X.Lace d a b c) (l : Live (d.left.axes T) e) :=
  X.laceL w (F := [e]) (by simpa [Lit]) (by simp)

/-- Quotient-weft on split slots. -/
abbrev laceR (w : X.Lace d a b c) (l : Lit (d.right.axes T) F) (f : Forest F) :
    QWeft (X.L d) (X.R d) (.clear _)
      ⟨a,[]⟩ ⟨b,X.cuts _ F⟩ ⟨c,X.cuts _ F⟩ where
  toWeft := w
  right_blank := ⟨w.right, (X.solid d.right w.right f).reg⟩
  left_blank := .nil w.left _
  final_blank := ⟨w.final, (X.solid d.out w.final f).reg⟩
  cuts _ := by simp only [X.cuts_R d l, List.map_nil, List.not_mem_nil, false_or]

abbrev edgeR (w : X.Lace d a b c) (l : Live (d.right.axes T) e) :=
  X.laceR w (F := [e]) (by simpa [Lit]) (by simp)

end


section
variable {P Q M : Type*} [Category.{0} P] [Preadditive P]
  [Category.{0} Q] [Preadditive Q] [Category.{0} M] [Preadditive M]
variable {p : (X.W d.left).Paint P} {q : (X.W d.right).Paint Q}
variable {r : (X.W d.out).Paint M}
variable {K : BiAdd P Q M}
variable {d} (k : WX.Paint.Pair (X.L d) (X.R d) p q r K)

/-- Restatement in the voice windows (rather than via limb projection). -/
abbrev pairStack {a : (X.W d.left).Tray} {b : (X.W d.right).Tray} {c : (X.W d.out).Tray}
    (w : QWeft (X.L d) (X.R d) (.clear _) a b c) :
    Stack K.day (X.link d) (p.tray a) (q.tray b) (r.tray c) :=
  k.stack w

end

namespace Glow

variable {P Q M : Type*} [Category.{0} P] [Preadditive P]
  [Category.{0} Q] [Preadditive Q] [Category.{0} M] [Preadditive M]
variable {p : (X.W d.left).Paint P} {q : (X.W d.right).Paint Q}
variable {r : (X.W d.out).Paint M}
variable {K : BiAdd P Q M}

variable {X d} (g : X.Glow d.left p) (h : X.Glow d.right q) (j : X.Glow d.out r)
variable (k : WX.Paint.Pair (X.L d) (X.R d) p q r K)

/-- Compatibility of phase with single-edge exterior products, via Stack on the
realized slots. -/
structure Exterior : Prop where
  left {a b c} (w : X.Lace d a b c) {e : Edge ℝ} (l : Live (d.left.axes T) e) :
    (X.pairStack k (X.edgeL w l)).Rel (X.pairStack k (X.edgeL w l))
      (g.edge l w.left) (.id _) (j.edge (l.mono (d.left_out T)) w.final)
  right {a b c} (w : X.Lace d a b c) {e : Edge ℝ} (l : Live (d.right.axes T) e) :
    (X.pairStack k (X.edgeR w l)).Rel (X.pairStack k (X.edgeR w l))
      (.id _) (h.edge l w.right) (j.edge (l.mono (d.right_out T)) w.final)

lemma dim_exterior : Exterior (dim X _ p) (dim X _ q) (dim X _ r) k where
  left w _ l := (Stack.Rel.id (X.pairStack k (X.edgeL w l))).relax
    (X.fuel_nonneg _ l) le_rfl (X.fuel_nonneg _ _) (by
      rw [Stack.fee_iff,map_zero,add_zero,X.link_fuel_L])
  right w _ l := (Stack.Rel.id (X.pairStack k (X.edgeR w l))).relax
    le_rfl (X.fuel_nonneg _ l) (X.fuel_nonneg _ _) (by
      rw [Stack.fee_iff,map_zero,zero_add,X.link_fuel_R])

end Glow

universe k

/-- Concert data on all six voices. -/
structure Orchestra where
  player (o : Voice) : Player.{k} X o
  K (d : Duet) : BiAdd (player d.left).P (player d.right).P (player d.out).P
  pair (d : Duet) : WX.Paint.Pair (X.L d) (X.R d)
    (player d.left).paint (player d.right).paint (player d.out).paint (K d)
  σ : (K .ba).Assoc (K .al) (K .bal) (K .bal')
  exterior (d : Duet) : (player d.left).glow.Exterior
    (player d.right).glow (player d.out).glow (pair d)
  coherent : (pair .ba).cmp.Coherent (pair .al).cmp (pair .bal).cmp (pair .bal').cmp
    X.assoc σ

namespace Orchestra
variable {X} (M : X.Orchestra) (d : Duet)

abbrev P (o) := (M.player o).P
abbrev paint (o) := (M.player o).paint

/-- Exterior comparison converter. -/
abbrev cmp :
    (X.tensor d).Compare (M.K d)
      (M.paint d.left).f (M.paint d.right).f (M.paint d.out).f :=
  (M.pair d).cmp

/-- Exterior product on slots, at a chosen quotient-weft. -/
abbrev stack {a : (X.W d.left).Tray} {b : (X.W d.right).Tray} {c : (X.W d.out).Tray}
    (w : QWeft (X.L d) (X.R d) (.clear _) a b c) :
    Stack (M.K d).day (X.link d)
      ((M.paint d.left).tray a) ((M.paint d.right).tray b) ((M.paint d.out).tray c) :=
  X.pairStack (M.pair d) w

/-- Exterior product on uncut sheaves. -/
abbrev model {a b c} (w : X.Lace d a b c) :
    Stack (M.K d).day (X.link d)
      ((M.paint d.left).pa a) ((M.paint d.right).pa b) ((M.paint d.out).pa c) :=
  M.stack d (w.nil _)

end Orchestra

/-! ## The integral concert -/

abbrev localPlayer (o) : X.Player o :=
  Player.silent X o ⟨𝟭 _⟩

abbrev localPair : WX.Paint.Pair (X.L d) (X.R d)
    (X.localPlayer d.left).paint (X.localPlayer d.right).paint (X.localPlayer d.out).paint
    (X.tensor d) where
  apart := X.apart d
  cmp := { app := fun _ _ => Iso.refl _
           naturality := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm }

/-- The integral concert, trivial phase. -/
@[instance_reducible]
def integral : Orchestra.{1} X where
  player := X.localPlayer
  K := X.tensor
  pair := X.localPair
  σ := X.assoc
  exterior _ := Glow.dim_exterior _
  coherent := by
    intro i a p
    change (X.assoc.app i a p).hom ≫ (X.tensor _).map (𝟙 _) (𝟙 _) ≫ 𝟙 _ =
      (X.tensor _).map (𝟙 _) (𝟙 _) ≫ 𝟙 _ ≫ (X.assoc.app i a p).hom
    simp only [BiAdd.map_id,Category.id_comp,Category.comp_id]

end Perf
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
