module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Atelier.Call

/-!
# Successive calls

Use the specification also after any chain through recipe
outputs / retained ports, provided just the original inputs are
retained at the final port. Chain criterion on scales is
semantic, no syntactic necessity.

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

def Clear (a : Bundle V) (ρ : a.file.A.C → ℕ) (k : ℕ) :=
  ∀ i, ρ i < k

lemma clear (a : Bundle V) (ρ) : ∃ k, Clear a ρ k := by
  cases nonempty_fintype a.file.A.C
  exact ⟨_,fun i => (Finset.le_sup (f := ρ) (Finset.mem_univ i)).trans_lt (Nat.lt_succ_self _)⟩

def Feed (a b : Bundle V) (f : b.file.L → a.file.L) :=
  ∀ τ, b.file.A.Realizes τ → ∀ n, Clear b τ n →
    ∃ ρ, a.file.A.Realizes ρ ∧ ∃ k ≤ n, Clear a ρ k ∧
      ∃ d, Later k d ∧ ((a.page ρ).pull f).vert d ≤ b.page τ

variable {a b e : Bundle V} {f : b.file.L → a.file.L}


omit [VerticalSystem] in
lemma Later.mono {m n d} (h : Later n d) (k : m ≤ n) : Later m d :=
  fun _ _ e => h fun _ i => e _ (k.trans i)

lemma Feed.refl (a : Bundle V) : Feed a a id := by
  intro τ t n k
  exact ⟨_,t,n,le_rfl,k,0,fun _ _ _ => rfl,fun _ => by simp [Raster.vert,Raster.pull,pad_pull_id]⟩

lemma Feed.trans {g} (h : Feed a b f) (j : Feed b e g) : Feed a e (f ∘ g) := by
  intro τ t n k
  obtain ⟨π,rπ,i,in',c,d',l',p'⟩ := j _ t _ k
  obtain ⟨ρ,rρ,s,si,c',d,l,p⟩ := h _ rπ _ c
  refine ⟨_,rρ,s,si.trans in',c',d+d',
    fun _ _ k => congrArg₂ (·+·) (l k) (l'.mono si k),le_trans ?_ p'⟩
  intro σ
  simpa [Raster.vert,Raster.pull,← Pad.vert_pull, pad_pull_comp,Pad.vert_vert] using
    Pad.vert_mono (Pad.pull_mono (p σ) g) (d' σ)

section
variable {I : Type} [Finite I] {u : I → Bundle V} (s : Step u)


lemma Feed.step (r) (m : r ∈ s.file.q) (h : r.x = 0) (y : Dial s.tail.C)
    (where_ : r.y = Dial.wire s.extra y) (i) :
    Feed (u i) ⟨s.file,r,m,h⟩ (s.pr i) := by
  intro τ t n c
  let ρ := τ ∘ s.slot i
  let g := clear (u i) ρ
  refine ⟨_,s.realizes_slot t i,Nat.find g,Nat.find_min' g (fun _ => c _),
    Nat.find_spec g, (fun σ => (s.pos i - y) (σ ∘ τ ∘ s.extra)),?_,?_⟩
  · intro σ τ' e
    exact congrArg _ (funext fun j => e _
      (Nat.find_min' g (fun _ => s.slot_lt_extra t _ _ j)))
  intro σ
  have h := Quiver.board_mono _ _ ((s.pass_le i).trans s.incoming_le) (σ ∘ τ)
  rw [Quiver.board_send] at h
  change Pad.vert ((Bundle.page (u i) ρ σ).pull _) _ ≤
    (s.file.pad τ σ).vert (-r.y (σ ∘ τ))
  rw [where_]
  refine le_trans ?_ (Pad.vert_mono h _)
  rw [Bundle.page,← Pad.vert_pull,Pad.vert_vert, Pad.vert_vert]
  apply le_of_eq
  congr 1
  change -((u i).port.y _) + (s.pos i _ - y _) = (s.pos i _ - ((u i).port.y _)) + - y _
  simp only [ρ, Function.comp_assoc]; abel


/-- Any output or retained port. -/
lemma Feed.recipe (r) (m : r ∈ s.file.q) (h : r.x = 0)
    (out : r ∈ s.outputs ∨ ∃ j, r = s.pass j (u j).port) (i) :
    Feed (u i) ⟨s.file,r,m,h⟩ (s.pr i) := by
  rcases out with k|⟨j,rfl⟩
  · obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp k
    exact Feed.step _ _ _ _ r.y (add_zero _) _
  · exact Feed.step _ _ _ _ _ (s.y_port j) _

end

variable {A : Angle V} {c : Call a.file.L} {H : ℕ} (r : Reel a A c H)

lemma Reel.feed : Feed a r.m.finish Prod.fst :=
  Feed.step r.m.step _ _ _ (Shuttle.advance a A.o r.B).y (add_zero _) none

lemma Reel.plays_of_feed {f} (k : Feed r.m.finish b f) {τ} (t : b.file.A.Realizes τ)
    (read : r.floor.pull f ≤ b.port.code) (w) : r.Plays w (b.page τ) f := by
  obtain ⟨n,nτ⟩ := clear b τ
  obtain ⟨ρ,u,l,_,q,d,lt,p⟩ := k τ t n nτ
  refine ⟨(home_port _ _ _).mono read,ρ,u,d,lt.mono (q _).le,w.free p⟩


/-- Can also reuse other sectorial signals after a call. -/
lemma Feed.face [SaveAPI] (k : Feed a b f) {ap v x}
    (h : ∀ ρ, a.file.A.Realizes ρ → ∀ w : View V, w.Face (a.page ρ) ap v x)
    (read : x.pull f ≤ b.port.code) {τ} (t : b.file.A.Realizes τ)
    (w : View V) : w.Face (b.page τ) ap v (x.pull f) := by
  obtain ⟨n,nτ⟩ := clear b τ
  obtain ⟨ρ,u,l,_,q,d,lt,p⟩ := k τ t n nτ
  let y := x.pull f
  let F σ r := ((a.page ρ σ).pull f).vert r ⊔ axis y 0
  have inb : w.Free (b.page τ) (fun σ => F σ (d σ)) :=
    ((w.free p).sup ((Reel.home_port b τ w).mono read)).weaken (by simp)
  intro z hz
  refine View.Sees.more (lt.thaw ?_ ?_ w) inb
  · intro _ _ e
    simp [F,Bundle.page,File.pad,show _ ∘ ρ = _ ∘ ρ from funext fun _ => e _ (q _)]
  intro w r
  let s := (a.page ρ).pull f ⊔ still (axis y (-r))
  have e : (fun σ => F σ r) = s.vert fun _ => r := by
    funext; simp [F,s,Raster.vert,Raster.pull,still,vert_axis]
  have home : w.Home (fun σ => F σ r) y := w.free (fun _ => le_sup_right)
  rw [e] at home ⊢
  exact (((h ρ u w).along f (w.free le_sup_left)).move r home) z hz


/-- Staged outputs qualify as high slots of subsequent calls. -/
lemma Reel.Staged.high [SaveAPI] [DigitLaws] {r : Reel a A c H} {K sp e δ R}
    (s : r.Staged K sp e δ R) (op : c.Open a A) (b) {τ} (t : r.m.step.frame.Realizes τ)
    (w : View V) : A.Wall w (r.m.finish.page τ) .ab 1 true (info (r.y b)) := by
  obtain ⟨_,plays⟩ := s.plays.exists
  let G := solo w (r.m.finish.page τ)
  have perf := plays _ _ G id (fun w _ => r.at_once op t w)
  have root := perf.root.mono (by
    change info (r.y b) ≤ r.span
    rw [← s.size.link]
    exact le_iSup₂_of_le _ (r.out b) le_rfl)
  apply (G.face_iff ..).mp _ w rfl
  rw [show A.dir 1 true = A.dir c.stripe.a true + (c.stripe.a-1) • (-A.o.axis) by
    change (- (1:ℝ)) • A.slant 1 = (- (1:ℝ)) • A.slant c.stripe.a + _
    unfold Angle.slant
    module]
  exact (perf.sector b).lo.plus (root.mul (sub_nonneg.mpr c.stripe.lo))


end Atelier

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
