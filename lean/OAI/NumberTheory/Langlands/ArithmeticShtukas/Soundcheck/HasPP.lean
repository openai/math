module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cylinder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Pair.PathJunction
public import OAI.NumberTheory.Langlands.WireSys.Sub

/-! The accessible subsystem. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
  {X Y : N} {s : Soundcheck p S F}

namespace Soundcheck

lemma Plays.congr {x : S.pred X} {a a' : K p → Sb (gen C (F X))}
    (h : s.Plays x a) (vS : s.Valid) (e : ∀ z, Good z → a z = a' z) : s.Plays x a' :=
  ⟨fun i => (e _ (vS.good i)).symm.trans (h.sample _),
   fun d hd => (h.mood d hd).congr vS.toValid fun z hz => by rw [e z hz]⟩

namespace Plays

lemma top : s.Plays (⊤ : S.pred X) (fun _ => ⊤) :=
  ⟨fun i => (s.still i).app_top.symm, fun _ _ => by
    simp only [lamp,genRed_top]
    exact (Mimes.top (s := s)).mood⟩

lemma bot (vS : s.Valid) : s.Plays (⊥ : S.pred X) (fun _ => ⊥) :=
  ⟨fun i => (s.still i).app_bot.symm, fun _ hd => by
    simp only [lamp,genRed_bot]
    exact (Mimes.bot vS hd).mood⟩

variable {x x' : S.pred X} {a a' : K p → Sb (gen C (F X))} [Subsingleton (Eval C)]

lemma cyl (h : s.Plays x a) (vS : s.Valid) (Y : N) :
    s.Plays (S.ten.cyl Y x) (fun z => genCyl F Y (a z)) := by
  constructor
  · intro i
    rw [h.sample]
    exact ((s.still i).app_cyl Y x).symm
  intro d hd
  exact (((h.mood d hd).tensor .base).act (F.mul X Y)).congr vS.toValid
    fun _ hz => (lamp_cyl F (mul_nonneg hd hz.vpos.le) ..).symm

variable [Rack.NatTransferWorks.{0,0}]

lemma sup (h : s.Plays x a) (k : s.Plays x' a') (vS : s.Valid) :
    s.Plays (x ⊔ x') (fun z => a z ⊔ a' z) := by
  simpa [Junction.plus,Pair.j] using Pair.plus (s := s) ⟨vS,aid _,_,_,_,_,h,k⟩

lemma inf (h : s.Plays x a) (k : s.Plays x' a') (vS : s.Valid) :
    s.Plays (x ⊓ x') (fun z => a z ⊓ a' z) := by
  simpa [Junction.minus,Pair.j] using Pair.minus (s := s) ⟨vS,aid _,_,_,_,_,h,k⟩

lemma map (h : s.Plays x a) (vS : s.Valid) (f : Mor X Y) :
    s.Plays (S.map f x) (fun z => ((gen C).map (F.map f)).push (a z)) := by
  simpa [Junction.plus,Pair.j] using Pair.plus (s := s) ⟨vS,f,_,_,_,_,h,bot vS⟩

lemma pre (h : s.Plays x a) (vS : s.Valid) (f : Mor Y X) :
    s.Plays (S.pre f x) (fun z => ((gen C).map (F.map f)).pull (a z)) := by
  simpa [Junction.minus,Pair.j] using Pair.minus (s := s) ⟨vS,f,_,_,_,_,top,h⟩

end Plays

variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}]

/-- The accessible system. -/
def Valid.access (vS : s.Valid) : S.Sub where
  mem x := s.Has x
  top := ⟨_,.top⟩
  bot := ⟨_,.bot vS⟩
  sup := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.sup k vS⟩
  inf := fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_,h.inf k vS⟩
  map f := fun ⟨_,h⟩ => ⟨_,h.map vS f⟩
  pre f := fun ⟨_,h⟩ => ⟨_,h.pre vS f⟩
  cyl Y := fun ⟨_,h⟩ => ⟨_,h.cyl vS Y⟩

theorem Valid.showtime (vS : s.Valid) (h : ∀ {X} (x : S.pred X), s.Has x) :
    ∃ f : Film p S F, s.Shows f := by
  choose x hx using @h
  have exists_view z : ∃ w : Still S F,
      Good z → ∀ {X} (u : S.pred X), @x X u z = w.genCut u := by
    by_cases hz : Good z
    · exact ⟨{
        app u := x u z
        app_top := (hx _).eq .top vS hz
        app_bot := (hx _).eq (.bot vS) vS hz
        app_sup u w := (hx _).eq ((hx u).sup (hx w) vS) vS hz
        app_inf u w := (hx _).eq ((hx u).inf (hx w) vS) vS hz
        app_map f u := (hx _).eq ((hx u).map vS f) vS hz
        app_pre f u := (hx _).eq ((hx u).pre vS f) vS hz
        app_cyl Y _ u := (hx _).eq ((hx u).cyl vS Y) vS hz
        rk_app u := (hx u).rank vS hz },fun _ _ _ => rfl⟩
    · obtain ⟨i,-⟩ := vS.peak 0
      exact ⟨s.still i,fun h => (hz h).elim⟩
  choose w hw using exists_view
  exact ⟨⟨w⟩,fun u => (hx u).congr vS fun z hz => hw z hz u⟩

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
