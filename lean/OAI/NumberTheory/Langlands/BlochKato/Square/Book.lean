module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Dance
public import OAI.NumberTheory.Langlands.BlochKato.Square.Interaction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Canopy and reader for a chosen shift monoid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width} {x y z : Fronds A}

/-- Raw pass assay, tested on all internal couples. -/
def assay (u v : Width) (x y z : Fronds A) :=
  ∀ {P Q : Post G ι}, P.w = u → Q.w = v → ∀ p : Couple P Q, p.Dance x y z

theorem assay_knob (k : Knob S) :
    assay u v (k.turn x) (k.turn y) (k.turn z) ↔ assay u v x y z :=
  ⟨fun h _ _ e f p => (p.dance_turn k).mp (h e f p),
    fun h _ _ e f p => (p.dance_turn k).mpr (h e f p)⟩

theorem shear_thin (hc : Admit c) (hu : ¬ Wide u) (x : Fronds A) :
    shear hc x (u+load c) = ⊥ := by
  unfold Wide at hu
  push Not at hu
  obtain ⟨i,hu⟩ := hu
  rw [← le_bot_iff, ← Pi.bot_apply (u+load c), ← shear_bot hc,
    ← gap_eq_zero,shear_gap,gap_eq_zero]
  exact (leaf_eq_bot (B:=bouquet A) u (x u) i hu).le

theorem assay_move (hc : Admit c) :
    assay (u+load c) v (shear hc x) y (shear hc z) ↔ assay u v x y z := by
  constructor
  · rintro h P Q rfl rfl p
    obtain ⟨_,_,s⟩ := p.into hc
    exact (s.dance_pre hc).mp (h s.plus.symm rfl s.src)
  · rintro h P Q e rfl p
    by_cases hu : Wide u
    · have k : P.w - load c = u := by rw [e,add_sub_cancel_right]
      obtain ⟨_,_,s⟩ := p.out hc (k.symm ▸ hu)
      exact (s.dance_pre hc).mpr (h (s.width.trans k) rfl s.dst)
    · exact p.dance_bot (by rw [e,shear_thin hc hu])

theorem couple_exists (hu : Wide u) (hv : Wide v) :
    ∃ P Q : Post G ι, P.w = u ∧ Q.w = v ∧ Couple P Q := by
  obtain ⟨P,i,rfl⟩ := Post.exists_inside (G:=G) (ι:=ι) u
  obtain ⟨_,j,rfl,d⟩ := Post.inside_apart (G:=G) (ι:=ι) P.supported v
  exact ⟨_,_,rfl,rfl,i,j,hu,hv,d.symm⟩

/-- A monoid of compound shifts including all ticket-pair shifts. -/
structure Book (A : Slots G ι S) [Setup A] where
  M : Type
  [monoid : AddCommMonoid M]
  op : M →+ Compound A
  ok (m) : Admit (op m)
  tag : Packets G ι →+ M
  tag_eq (F : _) : op (tag F) = tickets A F

attribute [instance] Book.monoid
attribute [simp] Book.tag_eq

namespace Book

open Langlands

variable (L : Book A)

abbrev canopy : Canopy where
  b := bouquet A
  P := L.M
  wt := (AddMonoidHom.mk' load (load_add (A:=A))).comp L.op
  nonneg m := load_nonneg (L.ok m).eff
  shift m := shear (L.ok m)
  zero x := by rw [shear_congr _ .zero (map_zero _),shear_zero]
  add m n x := by rw [← shear_add,shear_congr (L.ok (m+n)) ((L.ok m).add (L.ok n)) (map_add ..)]
  range _ := shear_range _
  gap_shift m := shear_gap _

theorem shift (m) : L.canopy.shift m = shear (L.ok m) := rfl
theorem wt (m) : L.canopy.wt m = load (L.op m) := rfl

theorem shift_tag (F) : L.canopy.shift (L.tag F) = shear (.tickets F) :=
  shear_congr (L.ok _) _ (L.tag_eq F)

theorem wt_tag (F) : L.canopy.wt (L.tag F) = weight F := by rw [L.wt,L.tag_eq,load_tickets]



open _root_.Filter Topology

theorem path_exists :
    ∃ g : GaugePath L.canopy, ∀ n, ∃ F, L.tag F = g.small n := by
  obtain ⟨F,f⟩ := Wide.exists_weight (G:=G) (ι:=ι) (w:=1) (fun _ => zero_lt_one)
  obtain ⟨u,anti,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : NNReal)
  have le (n) := anti.antitone (Nat.zero_le n)
  let v n := u 0 - u n
  have e (n) : v n + u n = u 0 := tsub_add_cancel_of_le (le n)
  have k (a : NNReal) (i) : L.canopy.wt (L.tag (a • F)) i = a := by
    rw [wt_tag]; change (a • F i).mass = _
    rw [MP.mass_smul,show (F i).mass = 1 from congrFun f i,mul_one]
  have lin (a b : NNReal) : (a + b) • F = a • F + b • F := add_smul a b F
  refine ⟨⟨L.tag (u 0 • F), fun n => L.tag (u n • F), fun n => L.tag (v n • F), ?_, ?_, ?_, ?_⟩,
    fun n => ⟨_,rfl⟩⟩
  · intro n; rw [← map_add,← lin,e]
  · intro n m h
    let a := u n - u m
    have ueq : u n = u m + a := (add_tsub_cancel_of_le (anti.antitone h)).symm
    have veq : v m = v n + a := by
      apply add_right_cancel (b:=u m)
      rw [e,add_assoc,add_comm a,← ueq,e]
    exact ⟨L.tag (a • F), by rw [veq,lin,map_add], by rw [ueq,lin,map_add]⟩
  · intro n i; rw [k]; exact_mod_cast pos n
  · rw [tendsto_pi_nhds]
    intro i
    simp only [k]
    have h : Tendsto v atTop (𝓝 (u 0)) := by simpa using tendsto_const_nhds (x:=u 0) |>.sub lim
    exact NNReal.continuous_coe.continuousAt.tendsto.comp h

def action : Interaction L.canopy where
  supported := Fronds.supported
  smul_gap g := (Knob.rename _ g).turn_gap
  smul_shift g p := (Knob.rename _ g).turn_shear (L.ok p)
  pass := assay
  comm := ⟨fun h _ _ e f p => p.dance_flip.mpr (h f e p.flip),
    fun h _ _ e f p => p.dance_flip.mpr (h f e p.flip)⟩
  mono hx hy hz h := by rintro _ _ rfl rfl p; exact p.dance_mono hx hy hz (h rfl rfl p)
  bot hx := by rintro _ _ rfl rfl p; exact p.dance_bot hx
  sup h k d d' := fun e f p => p.dance_sup (h e f p) (k e f p) d d'
  inf h := fun e f p => p.dance_inf (fun i => h i e f p)
  move m := assay_move (L.ok m)
  smul g := assay_knob (Knob.rename _ g)
  path := L.path_exists.choose
  payout {u x z} n h := by
    by_cases hu : Wide u
    · obtain ⟨_,Q,rfl,e,p⟩ := couple_exists (G:=G) (ι:=ι) hu (L.path_exists.choose.wide n)
      obtain ⟨F,f⟩ := L.path_exists.choose_spec n
      have d := h rfl e p
      rw [← e, ← f, shift_tag]
      exact p.prize_le d (by rw [e, ← f,wt_tag])
    · rw [shift,wt,shear_thin _ hu]; exact bot_le

abbrev reader := L.action.reader

end Book

end OAI.NumberTheory.Langlands.BlochKato.Square
