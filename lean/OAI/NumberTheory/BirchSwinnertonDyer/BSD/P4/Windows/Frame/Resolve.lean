module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windows.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Windows.Trim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex Opposite
open BSD SharedCat
namespace BSD.P4.Windows

variable {P : Probe.{0}}
open FM Adic Subobject

variable {p : ℕ} {U D : CochainComplex P.RAb ℤ} {g : U ⟶ D}

namespace Frame

variable (F : Frame p g) {n J : ℕ} {i j k : ℤ}

def turn (i j) (a : i+1=j) : D.X j ⟶ D.X i :=
  (F.wet i).lift fun b ↦ (F.wet j).π b ≫ F.back i j a b

lemma turn_at (a : i+1=j) (x : El (D.X j)) (b) :
    ap ((F.wet i).π b) (ap (F.turn i j a) x) =
      ap (F.back i j a b) (ap ((F.wet j).π b) x) := by
  rw [← ap_comp, turn, Rack.lift_π,ap_comp]

lemma turn_box (a : i+1=j) : MapsTo (F.turn i j a) (F.box n J j) (F.box n J i) := by
  rw [mapsTo_iff_mem]
  intro x hx
  apply (F.wet i).mem.mpr
  intro b hb
  rw [F.turn_at]
  exact ap_deep _ ((F.wet j).mem.mp hx b hb)

lemma sub (n J : ℕ) (w : F.width n ≤ J) : D.IsSub (F.box n J) := by
  refine .mk fun i j a ↦ mapsTo_iff_mem.mpr ?_
  intro x hx
  obtain ⟨y,z,hz,rfl⟩ := (F.wet i).split hx
  rw [map_add,map_nsmul]
  refine Subobject.add_mem _ ((F.wet j).paid _) ((F.wet j).mem.mpr fun b hb ↦ ?_)
  have := (mem_deep _).mpr (F.delay i j a n z (fun t ht ↦ hz t (ht.trans w)) b)
  rw [hz b hb,map_zero,sub_zero] at this
  exact mem_of_le (deep_anti (Nat.le_succ _)) this

lemma err_box (a : i+1=j) (a' : j+1=k) (x : El (D.X j))
    (hx : (F.wet j).Tail (F.width n) x) :
    ap (err F.turn i j k a a') x ∈ F.box (n+1) J j := by
  refine (F.wet j).mem.mpr fun b _ ↦ ?_
  let y := ap ((F.wet j).π b) x
  have key : ap (F.pulse i j a b) (ap (F.back i j a b) y) +
      ap (F.back j k a' b) (ap (F.pulse j k a' b) y) = y := by
    by_cases hn : b = 0
    · have : y = 0 := hx b (hn ▸ Nat.zero_le _)
      simp [this]
    generalize y = u
    rw [← ap_comp, ← ap_comp, ← ap_add, F.identity _ _ _ _ _ _ hn,ap_id]
  have h₁ := (mem_deep _).mpr (F.delay i j a n (ap (F.turn i j a) x)
    (fun b hb ↦ by rw [F.turn_at,hx b hb,map_zero]) b)
  rw [F.turn_at] at h₁
  have h₂ := ap_deep (F.back j k a' b) ((mem_deep _).mpr (F.delay j k a' n x hx b))
  rw [map_sub] at h₂
  rw [err,ap_sub,ap_id,ap_add,ap_comp,ap_comp,map_sub,map_add,F.turn_at]
  convert (deep p (n+1) _).neg_mem ((deep _ _ _).add_mem h₁ h₂) using 1
  unfold y at key
  nth_rw 1 [← key]
  abel


lemma narrow (w : F.width n ≤ J) : Flows D (F.box n (F.width n)) (F.box n J) := by
  refine unwind (p := p) F.turn (F.sub n J w) (fun _ _ a ↦ F.turn_box a)
    (fun _ _ a ↦ F.turn_box a) ?_ n (fun i x _ ↦ (F.wet i).paid x)
  intro i j k a b x hx
  obtain ⟨y,z,hz,rfl⟩ := (F.wet j).split hx
  refine ⟨0,by simp,?_⟩
  rw [smul_zero,sub_zero,map_add,map_nsmul]
  exact (F.box n J j).add_mem ((F.wet j).paid _)
    (mem_of_le ((F.wet j).antitone (Nat.le_succ _) le_rfl) (F.err_box a b z hz))

def high : View p D where
  wall n := F.box n (F.width n)
  sub n := F.sub n _ le_rfl
  fill := F.wet_fill
  small n i := (F.wet i).small (fun b ↦ F.small i b n)
  wrap _ i x := (F.wet i).paid x


lemma add (n m J : ℕ) (i) : F.box n J i = F.box (n+m) J i ⊔
    imageSubobject ((p^n • 𝟙 D).f i) := by
  change _ = _ ⊔ imageSubobject (p^n • 𝟙 (D.X i))
  apply le_antisymm
  · rw [FM.le_iff]
    intro x hx
    obtain ⟨y,z,hz,rfl⟩ := (F.wet i).split hx
    refine Subobject.add_mem _ (mem_of_le le_sup_right ?_)
      (mem_of_le le_sup_left ((F.wet i).tail_mem hz))
    simp [ap_nsmul₀]
  · refine sup_le ((F.wet i).antitone (Nat.le_add_right ..) le_rfl) ?_
    rw [FM.le_iff]
    intro x hx
    simp [ap_nsmul₀] at hx
    obtain ⟨_,rfl⟩ := hx; exact (F.wet i).paid _

lemma resolved : F.high.ladder.Resolved := by
  apply Ladder.resolve
  intro n m e
  let k := n+m
  let J := F.width k
  have nk : n ≤ k := Nat.le_add_right ..
  have mk : m ≤ k := Nat.le_add_left ..
  let A := F.sub m J (F.mono mk)
  let B := F.sub n J (F.mono nk)
  let M := F.high.sub k
  have h (i) : F.box m J i = (F.high.wall k i).pull ((p^n • 𝟙 D).f i) := by
    refine FM.ext_iff.mpr ?_
    intro x
    change _ ↔ x ∈ (F.box (n+m) J i).pull (p^n • 𝟙 (D.X i))
    rw [mem_pull,ap_nsmul₀,ap_id]
    exact ((F.wet i).insert (F.tf i) x).symm
  let a := trim M A (fun i ↦ (F.wet i).antitone mk le_rfl)
  let b := A.quot M (p^n • 𝟙 D) (fun i ↦ mapsTo_iff_le_pull.mpr (h i).le)
  let c := trim M B (fun i ↦ (F.wet i).antitone nk le_rfl)
  let d := trim B (F.high.sub n) (fun i ↦ (F.wet i).antitone le_rfl (F.mono nk))
  let f := trim A (F.high.sub m) (fun i ↦ (F.wet i).antitone le_rfl (F.mono mk))
  refine ⟨k,mk,_,_,a,b,c,d,f,inferInstanceAs (Epi a),?_,
    ses _ _ _ _ _ h (F.add n m J),
    (F.narrow (F.mono nk)).quasi _ _ _,?_,?_⟩
  · change a ≫ b = p^n • 𝟙 M.quotient
    rw [← cancel_epi M.π]
    unfold a b
    rw [π_trim_assoc,A.π_quot]
    simp
  · change c ≫ d = trim M (F.high.sub n) (fun i ↦ (F.wet_fill i).anti nk)
    rw [← cancel_epi M.π]
    unfold c d
    rw [π_trim_assoc,π_trim,π_trim]
  · change a ≫ f = trim M (F.high.sub m) (fun i ↦ (F.wet_fill i).anti mk)
    rw [← cancel_epi M.π]
    unfold a f
    rw [π_trim_assoc,π_trim,π_trim]


lemma touch (a : i+1=j) : MapsTo (F.turn i j a) (imageSubobject (g.f j))
    (imageSubobject (g.f i)) := by
  let r := (F.dry i).lift fun b ↦ (F.dry j).π b ≫ F.back i j a b
  have : g.f j ≫ F.turn i j a = r ≫ g.f i := by
    apply (F.wet i).hom_ext
    intro b
    unfold turn r
    rw [Category.assoc,Rack.lift_π, ← Category.assoc,F.gain,Category.assoc,
      F.gain,Preadditive.comp_nsmul,Rack.lift_π,Preadditive.nsmul_comp]
  change (imageSubobject (g.f j)).push (F.turn i j a) ≤ _
  rw [← image_comp,this,image_comp]
  exact push_le_image ..

def harbor (n i) := F.high.wall n i ⊔ imageSubobject (g.f i)

lemma harbor_sub (n) : D.IsSub (F.harbor n) := by
  have h := IsSub.top.push g
  simp only [push_top] at h
  exact (F.high.sub n).sup h


lemma secure (n : ℕ) : Flows D (fun _ ↦ ⊤) (F.harbor n) := by
  have rt i j a : MapsTo (F.turn i j a) (F.harbor n j) (F.harbor n i) :=
    (F.turn_box a).sup (F.touch a)
  refine unwind (p := p) F.turn (F.harbor_sub n) rt (fun _ _ _ ↦ MapsTo.top ..)
    ?_ n (fun i x _ ↦ mem_of_le le_sup_left ((F.wet i).paid x))
  intro i j k a a' x _
  have e : MapsTo (err F.turn i j k a a') (F.harbor n j) (F.harbor n j) :=
    (MapsTo.id _).sub (((rt _ _ a).comp (F.harbor_sub n _ _)).add
      ((F.harbor_sub n ..).comp (rt _ _ a')))
  obtain ⟨y,hy⟩ := (F.dry j).patch 0 (fun b ↦ ap ((F.wet j).π b) x)
  have h := F.err_box (n := 0) (J := F.width n) a a' (x - ap (g.f j) y) (by
    rw [F.zero]
    intro b hb
    obtain rfl : b = 0 := by omega
    rw [map_sub,F.heat,pow_zero,one_smul,hy 0 le_rfl,sub_self])
  obtain ⟨u,v,hv,q⟩ := (F.wet j).split h
  rw [map_sub,zero_add,pow_one] at q
  refine ⟨u,by simp,?_⟩
  rw [sub_eq_iff_eq_add.mp q,add_assoc,add_sub_cancel_left]
  exact (F.harbor n j).add_mem (mem_of_le le_sup_left ((F.wet j).tail_mem hv))
    (mapsTo_iff_mem.mp e (mem_of_le le_sup_right (by simp)))


def low : View p U where
  wall := F.bridge
  sub n := (F.high.sub n).pull g
  fill := F.bridge_fill
  small n i := by
    have h := MapsTo.pull (g.f i) (F.high.wall n i)
    have := h.mono_quot_iff.mpr rfl
    have e := elen_le_of_mono h.quot
    exact ne_top_of_le_ne_top (F.high.small n i) e
  wrap n i x := by
    rw [bridge,mem_pull,map_nsmul]
    exact (F.wet i).paid _

def rise : F.low.band ⟶ F.high.band where
  app n := (F.low.sub n.unop).quot (F.high.sub n.unop) g (fun _ ↦ MapsTo.pull ..)
  naturality := fun n m z ↦ by
    dsimp [View.band]
    rw [← cancel_epi (F.low.sub n.unop).π, π_trim_assoc, IsSub.π_quot,
      IsSub.π_quot_assoc, π_trim]

lemma rise_quasi (n) : QuasiIso (F.rise.app n) := by
  have h := ses (F.low.sub n.unop) (F.high.sub n.unop) (F.harbor_sub n.unop)
    (fun _ ↦ MapsTo.pull ..) (fun _ ↦ le_sup_left) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact h.quasiIso_f_iff.mpr ((F.secure _).acyclic _)

variable [P.Saturated]
include F

lemma quasi : QuasiIso g :=
  F.low.ladder.quasi F.high.ladder g F.rise F.rise_quasi (fun n ↦
    (F.low.sub n.unop).π_quot (F.high.sub _) g (fun _ ↦ MapsTo.pull ..))


lemma reduction_small (n : ℕ) {Y : CochainComplex P.RAb ℤ} (f : U ⟶ Y)
    (h : IsSES (p^n • 𝟙 U) f) (i : ℤ) :
    (Y.homology i).entropy ≠ ⊤ :=
  F.low.ladder.mod_small
    (F.low.ladder.transfer F.high.ladder F.resolved F.rise F.rise_quasi)
    n f h i

end Frame
end BSD.P4.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
