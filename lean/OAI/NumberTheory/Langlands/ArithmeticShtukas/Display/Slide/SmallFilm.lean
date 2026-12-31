module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Slide.Film
import OAI.NumberTheory.Langlands.Replay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.RigArrow
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Countable films suffice by rank separability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires Filter
open scoped Topology

namespace Slide

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {P : Pod B D}
variable {U : UFrame I}
variable {J : Type} {W : UFrame J}

local notation "Low" => U.brew fun _ => B
local notation "see" => U.pass fun _ => B

variable [ExtensionKit.{0,0}] [B.Central] {Lid : Slide S a} [U.CI]
  {d : ℝ} {X : (Lid.rig U).actor.N}

local notation "R" => Lid.rig U

namespace Valid

omit [Serre.Available.{0}] [Brew] [Blend] [ExtensionKit.{0,0}] [U.CI] in
private lemma same {C : Ac} [Abel C] [Measured C] {A : C} (p q : Sb A)
    (h : (len C).sb p = (len C).sb q)
    (hg : (len C).sb p - (len C).sb (p ⊓ q) ≤ 0) : p = q := by
  have e (x : Sb A) (le : p ⊓ q ≤ x) (b : (len C).sb x ≤ (len C).sb p) : p ⊓ q = x := by
    by_contra ne
    exact not_lt_of_ge (b.trans (sub_nonpos.mp hg))
      ((len_faithful C).sb_strictMono A (lt_of_le_of_ne le ne))
  exact (e p inf_le_left le_rfl).symm.trans (e q inf_le_right h.ge)

variable (h : Lid.Valid P)
include h

private lemma sample {ε : I → ℝ} (hε : Tendsto ε U.f (𝓝 0)) (pos : ∀ i, 0 < ε i)
    (x : a.Ends ℕ)
    (sep : ∀ (w : Witness P) (z : a.End) (d : ℝ), 0 < d →
      ∃ n, w.read (x n) < w.read z + d)
    (p : Sb ((R).actor.W.eval d X)) (z : a.Ends I) :
    ∃ n : I → ℕ, ((R).ep z).sp p = ((R).ep (x ∘ n)).sp p := by
  let q := ((R).ep z).sp p
  let t : (R).actor.Test := ⟨d, X, (R).static.sub q, p⟩
  obtain ⟨w,hw⟩ := h.cert U t
  choose n hn using fun i => sep (w i) (z i) _ (pos i)
  have eq (y : a.Ends I) :
      (t.sp ((R).ep y)).gap =
      (len (Low).C).sb q - (len (Low).C).sb (q ⊓ ((R).ep y).sp p) := by
    simp only [Test.gap,Test.sp,t,(h.holds U).ep_static_sub]
  refine ⟨n,same q _ ?_ ?_⟩
  · unfold q
    rw [Spree.len_sp, Spree.len_sp,
      (h.holds U).ep_scale, (h.holds U).ep_scale]
  · rw [←eq]
    have le := le_of_tendsto_of_tendsto' (hw.ep_self h (x ∘ n))
      ((hw.ep_self h z).add hε) (fun i => (hn i).le)
    refine le.trans ?_
    rw [add_zero,eq]
    simp only [q,inf_idem,sub_self,le_refl]

lemma small_replacement (sep : Separable a P)
    {p : Sb ((R).actor.W.eval d X)} {f} (rep : Lid.Represents p f) :
    ∃ (x : a.Ends ℕ) (m : I → D.Pt → ℕ),
      Lid.Represents p (fun i z => f i (x (m i z))) := by
  obtain ⟨x,hx⟩ := sep
  have seek (w : Witness P) (z : a.End) (d : ℝ) (hd : 0 < d) :
      ∃ n, w.read (x n) < w.read z + d := by
    obtain ⟨W,hW⟩ := hx z z.2
    have t : Tendsto (fun n => w.read (x n)) W.f (𝓝 (w.read z)) :=
      tendsto_const_nhds.add (hW _ w.poly w.d)
    exact (t.eventually (gt_mem_nhds (lt_add_of_pos_right _ hd))).exists
  obtain ⟨e,_,e_pos,te⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨u,tu⟩ := UFrame.CI.exists_tendsto U
  let δ i z n := (len B.C).sbDist (f i z) (f i (x n))
  have pick (i z) : ∃ n, ∀ k, δ i z n ≤ δ i z k + e (u i) := by
    obtain ⟨n,hn⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf (δ i z)) (e_pos (u i)))
    have bdd : BddBelow (Set.range (δ i z)) :=
      ⟨0,Set.forall_mem_range.mpr fun k => UFrame.sbDist_nonneg ..⟩
    exact ⟨n,fun k => hn.le.trans (add_le_add (ciInf_le bdd k) le_rfl)⟩
  choose m hm using pick
  refine ⟨x,m,rep.change (seam_iff.mpr fun z => (U.bsub_eq_iff _ d X _ _).mpr ?_)⟩
  obtain ⟨n,hn⟩ := sample h (te.comp tu) (fun i => e_pos (u i)) x seek p z
  have t : Tendsto (fun i => δ i (z i) (n i)) U.f (𝓝 0) :=
    (U.bsub_eq_iff _ d X (fun i => f i (z i)) (fun i => f i (x (n i)))).mp
      ((rep.ep z).symm.trans (hn.trans (rep.ep (x ∘ n))))
  have t' := t.add (te.comp tu)
  rw [zero_add] at t'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t'
    (fun i => UFrame.sbDist_nonneg ..) (fun i => hm i (z i) (n i))

lemma small_film (sep : Separable a P)
    (p : Sb ((R).actor.W.eval d X)) :
    ∃ f : Film D X d, (∀ i, (Set.range (f i)).Countable) ∧ Lid.Represents p f := by
  obtain ⟨_,hm⟩ := h.saturation
  obtain ⟨f,hf,_⟩ := hm.of_cut p
  obtain ⟨x,m,r⟩ := h.small_replacement sep hf
  refine ⟨_,fun i => ?_,r⟩
  apply (Set.countable_range (fun n => f i (x n))).mono
  rintro _ ⟨z,rfl⟩
  exact ⟨m i z,rfl⟩

end Valid
end Slide
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
