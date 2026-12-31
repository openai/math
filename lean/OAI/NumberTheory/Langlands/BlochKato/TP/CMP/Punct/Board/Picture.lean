module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Lens.Display
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Simplex
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Return.Coset

/-!
# Matching fixed-color sector slots to a simplex model
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

namespace Board

open Function Finset DC
open scoped Classical

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι}
  {J : Finset ℕ} (B : Board D J)


/-- Arbitrarily wide cliques separate. -/
theorem separate {s : Finset ℕ} (hs : s ⊆ J) {x : X} (h : ∀ n, x ∈ B.kern (B.wide n) s) : x = 0 := by
  obtain ⟨q,hq⟩ := D.cover x
  obtain ⟨z,hz⟩ := B.spare
  have no : z ∉ B.axes s := by
    rintro k
    obtain ⟨i,hi,e⟩ := B.mem_axes.mp k
    exact hz i (hs hi) e
  have u : D.On x (⋂ a, high total a) := by
    refine (D.on_iInter (fun _ => closed_high cont_total _)).mpr (fun a => ?_)
    let C : Cap D := ⟨a⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (a - total q)
    have tall (i : ι) : (n : ℝ) < B.wide n i := lt_add_of_pos_left _ (B.pos i)
    have ht : D.On (C.cut x) (tail (B.axes s) q (B.wide n)) := by
      refine ((C.keeps_cut _ hq).inter (C.on_cut x)).mono (fun p hp i _ _ _ _ => ?_)
      have g := window_total q a i hp
      exact .inl ⟨g.1,LT.lt.trans g.2 (add_lt_add_of_le_of_lt le_rfl (hn.trans (tall i)))⟩
    suffices C.cut x = 0 from D.mem_part.mp (C.zero_cut.mp this)
    refine C.tail_injective B.broad (fun i _ => (tall i).trans_le' (Nat.cast_nonneg _)) no (C.on_cut x) ht ?_
    rw [← sub_add_cancel (C.cut x) x, add_comm]
    exact Submodule.add_mem_sup (h n) (SModEq.sub_mem.mp (C.mod_cut x))
  exact u.zero (fun p hp => (lt_add_one (total p)).not_ge
    (Set.mem_iInter.mp hp (total p + 1)))

variable {C : Type} {h : ℝ} {G : Germ E.R h} {L : Lens J C G}
  {u : Tape C} {A : Easel E.R J}

structure Picture (F : L.Display u A) where
  paint (s k) : A.obj s k →ₗ[E.R] X
  natural {s t : Finset ℕ} (a : s ⊆ t) (k l x) :
    paint t l (A.arr a k l x) = paint s k x
  faithful (s k) : Injective (paint s k)
  support (s k x) : D.On (paint s k x) (B.seat s)
  fine (s k n) : ∃ D' p, (F.showAt s k D' p).ker ≤ (B.kern (B.wide n) s).comap (paint s k)

namespace Picture
variable {B} {F : L.Display u A} (P : B.Picture F)

include P

theorem separated (s k) :
    ∃ d : ℕ → ShortFan h, ∃ p : ∀ n, L.probe s u (d n),
      (⨅ n, (F.showAt s k (d n) (p n)).ker) = ⊥ := by
  choose d p le using P.fine s k
  refine ⟨d,p,bot_unique (fun x hx => ?_)⟩
  rw [Submodule.mem_iInf] at hx
  apply P.faithful s k
  rw [map_zero]
  exact B.separate k.sub (fun n => le n (hx n))

theorem into_inj (s k) : Injective (F.into s k) := by
  obtain ⟨d,p,e⟩ := P.separated s k
  refine F.inj k (fun x hx => ?_)
  change x ∈ (⊥ : Submodule E.R _)
  rw [← e,Submodule.mem_iInf]
  exact fun _ => hx _ _

theorem vertex (i k) : Surjective (F.into {i} k) := by
  obtain ⟨_,p,le⟩ := P.fine {i} k 0
  rw [kern,B.axes_singleton,D.clique_singleton,Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr (P.faithful _ k)] at le
  exact F.surj_one k p (LinearMap.ker_eq_bot.mp (bot_unique le))

private theorem into_surj (s k) (stone : E.Stone (A.obj s k))
    (loc : ∀ d', Loc E (G.val d')) : Surjective (F.into s k) := by
  intro y
  obtain ⟨d,p,e⟩ := P.separated s k
  let I := {d // L.probe s u d}
  let f (i : I) := F.showAt s k i.val i.prop
  choose x hx using fun i : I => F.approx k i.prop y
  let K (i) := (f i).ker
  let g (n) : I := ⟨d n,p n⟩
  have eq : (⨅ i, K i) = ⨅ n, K (g n) :=
    le_antisymm (le_iInf (fun n => iInf_le K (g n))) (e.le.trans bot_le)
  have solid (i) : E.Compact (K i : Set (A.obj s k)) := by
    exact shut_ker (f i) stone LinearMap.id
  let U (i) := {z | z - x i ∈ K i}
  have mem (z i) : z ∈ U i ↔ f i z = y.val i.val := by
    change f i (z - x i) = 0 ↔ _
    rw [map_sub,sub_eq_zero]
    exact eq_iff_eq_cancel_left.mpr (hx i)
  have mono (i j : I) (a : i.val ≤ j.val) : U j ⊆ U i :=
    fun _ hz => (mem ..).mpr (F.down k i.prop j.prop a ((mem ..).mp hz))
  have hd : Directed (· ≥ ·) U := by
    intro i j
    obtain ⟨_,r,a,b⟩ := L.join k i.prop j.prop
    exact ⟨⟨_,r⟩,mono i _ a,mono j _ b⟩
  obtain ⟨z,hz⟩ := Return.cosets' stone K solid x hd g eq
  exact ⟨z,L.slot_ext (fun d p => (F.read s k d p z).trans
    ((mem z ⟨d,p⟩).mp (hz ⟨d,p⟩)))⟩

omit P in
private theorem transport {R : Type} [Ring R] {A C : Easel R J} {W : Ob R}
    (h : Easel.Calculation W A)
    (f : A.Pipe C) (hf : ∀ s k, Bijective (f.app s k)) :
    Easel.Calculation W C := by
  have bij : Bijective f.whole.f :=
    ⟨f.cx_inj (fun _ _ => (hf _ _).1), f.cx_surj (fun _ _ => (hf _ _).2)⟩
  refine ⟨Easel.Profile.of_detect (f.whole.inv bij) h.whole ?_, ?_⟩
  · intro d _
    exact fun x y e => by rw [← f.whole.H_inv_H bij d x, ← f.whole.H_inv_H bij d y,e]
  · intro d lt I hn hi
    have := h.thin d lt I hn hi
    exact (f.quasi (fun _ _ => hf _ _) d).2.subsingleton

theorem disk (eq : ∀ s k, (P.paint s k).range = D.part (quad 0 ∩ B.seat s))
    (loc : ∀ d', Loc E (G.val d')) (W : Ob E.R) :
    Easel.Calculation W (L.line u) := by
  let f : A.Pipe B.diskModel :=
    { app := fun s k => (P.paint s k).codRestrict _ (fun x =>
        (eq s k).le ⟨x,rfl⟩)
      comm := fun a k l x => Subtype.ext (P.natural a k l x).symm }
  have bij (s k) : Bijective (f.app s k) := by
    constructor
    · intro x y e
      have h := congrArg Subtype.val e
      exact P.faithful s k h
    · intro y
      obtain ⟨x,h⟩ := (eq s k).ge y.prop
      exact ⟨x,Subtype.ext h⟩
  refine transport ((B.disk W).of_iso f bij) F.pipe (fun s k =>
    ⟨P.into_inj s k, P.into_surj s k ?_ loc⟩)
  apply solid_top_iff.mp
  apply solid_of_map _ (P.faithful s k)
  rw [Submodule.map_top,eq]
  exact D.solid_part Set.inter_subset_left

/-- Paint, then project. -/
def send (n) : A.Pipe (B.system n) where
  app s k := (B.proj (B.wide n) s).comp ((P.paint s k).codRestrict (B.row s)
    (fun x => (P.support s k x).mem))
  comm a k l x := by
    simp only [LinearMap.comp_apply]
    exact (B.arr_proj a k l _).trans
      (congrArg _ (Subtype.ext (P.natural a k l x).symm))

theorem send_zero (n s k x) :
    (P.send n).app s k x = 0 ↔ P.paint s k x ∈ B.kern (B.wide n) s :=
  B.proj_zero ⟨_,(P.support s k x).mem⟩

/-- The reverse cofinality condition tested on single edges of
one star (root r). -/
def StarBound (s) (k : Face J s) (d') (p : L.probe s u d') : Prop :=
  ∃ r ∈ s, ∃ t : ℝ, ∀ i ∈ s, i ≠ r → ∀ x,
    P.paint s k x ∈ D.K (B.mark i) (B.mark r) t →
    F.showAt s k d' p x = 0

theorem star_down {s k d' p e' q} (a : (d' : ShortFan _) ≤ e') (h : P.StarBound s k e' q) :
    P.StarBound s k d' p := by
  obtain ⟨r,hr,t,h⟩ := h
  refine ⟨r,hr,t, fun i hi ne x hx => ?_⟩
  have := F.comm le_rfl k k p q a x
  rwa [A.self,h i hi ne x hx,map_zero,map_zero,eq_comm] at this

private theorem down (onto : ∀ s k, B.row s ≤ (P.paint s k).range)
    (s k d' p) (h : P.StarBound s k d' p) :
    ∃ n, ((P.send n).app s k).ker ≤ (F.showAt s k d' p).ker := by
  obtain ⟨r,hr,t,h⟩ := h
  obtain ⟨n,hn⟩ := exists_nat_gt t
  let w := B.wide n
  have tall (i) : (n : ℝ) < w i := lt_add_of_pos_left _ (B.pos i)
  have hw (i) := (Nat.cast_nonneg (α := ℝ) n).trans (tall i).le
  let Q := (F.showAt s k d' p).ker
  let Y := (Q.map (P.paint s k)).comap (D.cut (B.seat s))
  have one (i) (hi : i ∈ B.axes s) : D.K i (B.mark r) (w i) ≤ Y := by
    obtain ⟨i,ii,rfl⟩ := B.mem_axes.mp hi
    by_cases ne : i = r
    · subst i; rw [D.selfK]; exact bot_le
    refine (D.anti (hn.trans (tall _)).le).trans (fun x hx => ?_)
    obtain ⟨v,hv⟩ := onto s k (D.on_cut (B.seat s) x).mem
    exact ⟨v,h i ii ne v (hv ▸ D.honors_K
      (D.bed_honors hi (B.marked hr) B.b _ 0) hx),hv⟩
  have all : B.kern w s ≤ Y := by
    refine D.clique_le (fun i hi j hj =>
      (D.tri i (B.mark r) j (hw _) (hw _)).trans (sup_le (one i hi) ?_))
    rw [D.sym]
    exact one j hj
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨v,vq,e⟩ := all ((P.send_zero n s k x).mp hx)
  exact P.faithful s k (e.trans (P.support s k x).eq) ▸ vq

theorem laurent (onto : ∀ s k, B.row s ≤ (P.paint s k).range)
    (star : ∀ s k d' p, P.StarBound s k d' p)
    (many : 2 ≤ #J) {W} (hw : B.Size W) :
    Easel.Calculation W (L.line u) := by
  have cof : F.Cofinal P.send := by
    constructor
    · intro n s k y
      obtain ⟨x,rfl⟩ := B.surj (B.wide n) s y
      obtain ⟨v,e⟩ := onto s k x.prop
      refine ⟨v,?_⟩
      exact congrArg (B.proj _ _) (show (⟨_,(P.support s k v).mem⟩ : B.row s) = x from
        Subtype.ext e)
    · intro n s k
      obtain ⟨_,p,le⟩ := P.fine s k n
      exact ⟨_,p,fun x hx => (P.send_zero n s k x).mpr (le hx)⟩
    · exact fun s k d' p => P.down onto s k d' p (star s k d' p)
  obtain ⟨M⟩ := cof.limit B.step (fun n s k x =>
    B.lower_proj (B.wide_mono (Nat.le_succ n)) s k ⟨_,(P.support s k x).mem⟩)
  exact B.laurent many hw M

end Picture
end Board
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
