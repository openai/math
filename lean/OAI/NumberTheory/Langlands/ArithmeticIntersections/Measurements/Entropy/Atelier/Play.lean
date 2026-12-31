module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Call.Pallet

/-!
# Realizability

Use as wires all cables. Thus even unused auxiliary signals
(if they were cables in the final tableau) can be brought along.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Atelier

variable {lens : Unit} [Observer lens]

open Desk _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Thin Filter
open scoped RealInnerProductSpace ENNReal Topology Classical
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

open Kaleid Film

omit [VerticalSystem] [Nonempty L] in
lemma finite_wires (R) : {x : L → ℤ | Small R x}.Finite := by
  refine (Set.Finite.pi fun _ => Set.finite_Icc ⌈-R⌉ ⌊R⌋).subset ?_
  intro x hx i _
  exact ⟨Int.ceil_le.mpr (abs_le.mp (hx i)).1,Int.le_floor.mpr (abs_le.mp (hx i)).2⟩

variable {a : Bundle V} {A : Angle V} {c : Call a.file.L} {H : ℕ} {K : Device H} {δ R}

structure Print (K : Device H) (a : Bundle V) (A : Angle V)
    (c : Call a.file.L) (δ R : ℝ) where
  j : Job keying
  T : State j c.Strip
  l : Multiset (Request keying c.Strip)
  y : Cellar c.s H → Pic keying c.Strip
  ok : Issued K c.shoot c.stripe δ R T l y
  set : j.M = A.M
  ready : c.Open a A

namespace Print
variable (p : Print K a A c δ R)

abbrev B := (Call.spools p.T.keys).both
abbrev deck := a.file.L × p.B
abbrev im := c.read p.T.keys

def wires : Set (p.deck → ℤ) := {x | ∃ y, Cable p.T R y ∧ y ∘ p.im = x}

lemma width : ∀ x ∈ p.wires, Small R x := by
  rintro _ ⟨_,h,rfl⟩ l
  exact h.bound _ ()

lemma contained : info p.im ≤ joint a p.B := by
  rw [im,c.code_read]
  exact sup_le_sup (Code.pull_mono p.ready.1 _) le_rfl

lemma link : (⨆ x ∈ p.wires, info x) = info p.im := by
  apply le_antisymm
  · refine iSup₂_le ?_
    rintro _ ⟨_,_,rfl⟩
    exact info_map_le ..
  · refine (show Coupled c.shoot p.T.keys p.im from c.coupled _).trans ?_
    exact sup_le
      (iSup₂_le (fun x h => le_iSup₂_of_le _ ⟨_,p.ok.inputs x h,rfl⟩ le_rfl))
      (iSup_le (fun i => le_iSup₂_of_le _ ⟨_,p.ok.pads _ i.property,rfl⟩ le_rfl))

abbrev order := keying.order A.M A.ap p.im

abbrev reel : Reel a A c H where
  B := Call.spools p.T.keys
  m := ⟨p.l.map p.order,fun _ h => by
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp h
    exact (info_map_le ..).trans p.contained⟩
  wires := p.wires
  many := (finite_wires R).subset p.width
  y b := p.y b ∘ p.im
  out b := ⟨_, p.ok.outputs b, rfl⟩

lemma size : p.reel.Size R where
  link := p.link.trans (c.code_read _)
  input i h := ⟨_,p.ok.inputs (c.shoot.x i) (.inr ⟨i,h,rfl⟩),rfl⟩
  extra := ⟨_,p.ok.inputs _ (.inl rfl),rfl⟩
  small := p.width
  touch h b u := by
    obtain ⟨red,blue⟩ := Call.probes (p.ok.colors b) h (Classical.arbitrary _)
    cases u
    · refine ⟨_,_,red,?_⟩
      rintro (_|(_|_)) ne
      · rfl
      · exact (ne rfl).elim
      · rfl
    · refine ⟨_,_,blue,?_⟩
      rintro (_|(_|_)) ne
      · rfl
      · rfl
      · exact (ne rfl).elim
  rays := by
    intro s hs
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hs
    exact ⟨_,rfl⟩
  sides := by
    intro s hs
    obtain ⟨b,h,rfl⟩ := Multiset.mem_map.mp hs
    refine ⟨?_,_,⟨_,(p.ok.sides _ h).2,rfl⟩,rfl⟩
    change |A.M * _| ≤ _
    rw [abs_mul,abs_of_pos A.mpos]
    exact mul_le_mul_of_nonneg_left (p.ok.sides _ h).1 A.mpos.le

lemma fee : (p.reel.m.sides.map Side.cost).sum - log (Nat.card p.B) ≤ δ*A.weight := by
  have h : p.j.cone.arch = A.weight := by
    simp [Job.cone,Angle.weight,p.set]
  have k := p.ok.cost
  rw [h,p.set] at k
  rw [show Nat.card p.B = Nat.card (keying.Bank p.T.keys) from Nat.card_congr (Call.fit _)]
  change ((p.l.map p.order).map Side.cost).sum - log (Nat.card (keying.Bank p.T.keys)) ≤ _
  rw [Multiset.map_map,keying.credit,sub_le_iff_le_add']
  exact k

variable {sp : File V → Prop} [SaveAPI] [StripLaw V sp] {e : ℝ} {rigid : Bool}
  (g : Generated sp a.file) (h : a.Ready rigid A.o e)
include g h

lemma lit {ρ} (r : p.reel.m.step.frame.Realizes ρ) (w) :
    Lit A c.shoot p.l w (p.reel.m.window ρ) p.im where
  root := (p.reel.m.faces r g h w).mono p.contained
  hi i m := (p.ready.2 _ (p.reel.m.step.realizes_slot r none) w i m).along
    Prod.fst (w.free (p.reel.m.has_original ρ))
  sides b m := by
    have f := p.reel.m.sides_done r g h (p.order b) (Multiset.mem_map.mpr ⟨_,m,rfl⟩) w
    change w.Face _ _ ((b.cut.edge A.M).vec _) _ at f
    rw [A.side_vec] at f
    have v := f.mul (inv_pos.mpr A.mpos).le
    rw [inv_smul_smul₀ A.mpos.ne'] at v
    exact v


omit g h [StripLaw V sp] [VerticalSystem] in
private lemma socket_pull {X Y Z : Type} (s : Subject keying X) (z : Y → Domain X) (f : Z → Y) :
    socket s (z ∘ f) = (socket s z).pull f := by
  rw [socket_eq,socket_eq,Code.pull_sup,Code.pull_iSup]
  rfl

variable [DigitLaws]

lemma reception {w : View V} {t : Raster V L} {f}
    (k : p.reel.Plays w t f) :
    Lit A c.shoot p.l w t (p.im ∘ f) := by
  obtain ⟨home,ρ,r,d,late,retain⟩ := k
  let next := p.reel.m.next ρ
  let promo (σ : Scale) := A.o.sign * σ next
  have l : Later next (promo - d) :=
    fun _ _ k => by simp [promo,k _ le_rfl,late k]
  apply p.ok.reception (p.lit g h r) (c.coupled _) (p.reel.m.uses r) l f
  · refine retain.mono le_rfl ?_
    intro σ
    have v := p.reel.m.page_ge ρ σ
    have k := Pad.vert_mono (Pad.pull_mono v f) (d σ)
    simpa [Raster.vert,Raster.pull,Pad.vert_pull,Pad.vert_vert,
      sub_eq_add_neg,promo,next,add_comm] using k
  · rw [socket_pull,im,c.aperture]
    exact home

lemma staged : p.reel.Staged K sp e δ R where
  size := p.size
  made := p.reel.m.made g
  cheap := by
    obtain ⟨_,r,b⟩ := p.reel.m.active g h
    exact ⟨_,r,b.trans p.fee⟩
  plays := by
    filter_upwards [p.ok.agreement A] with k hk L _ _ t G f hf
    have q := beam (G := G) fun _ i => p.reception g h (hf _ i)
    have wire : info (p.im ∘ f) = p.reel.span.pull f :=
      congrArg (Code.pull · f) (c.code_read _)
    constructor
    · rw [← wire]; exact q.root
    · rintro _ ⟨_,hx,rfl⟩
      exact p.ok.clipped q hx
    · exact p.ok.sector q
    · exact hk _ _ _ _ q
    · rw [← wire]
      intro h
      exact p.ok.quiet q ((c.coupled _).pull f)
        (by rw [socket_pull,im,c.aperture]; exact h)

end Print

theorem implement [SaveAPI] [DigitLaws] (sp : File V → Prop) [StripLaw V sp]
    {N C d} (pos : 0 < H) (im : Image N C d K) : Realizable sp N d K := by
  intro a A _ _ g r c op size M lo small δ p u
  let j : Job keying := ⟨h H^5,A.M, by unfold Kaleid.h; positivity, by
    have l : (1 : ℝ) ≤ H := by exact_mod_cast pos
    exact pow_le_one₀ (by unfold Kaleid.h; positivity) (one_div_le_one_div_of_le zero_lt_one l
      |>.trans_eq (one_div_one)), A.big⟩
  obtain ⟨T,l,y,ok⟩ := issue im j pos rfl c.shoot c.stripe size lo (Call.size small) p u
  exact ⟨_, Print.staged ⟨_,T,l,y,ok,rfl,op⟩ g r⟩

end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
