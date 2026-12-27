module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Rapid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered

/-!
# A frame for totaling both lanes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.CategoryTheory CategoryTheory Limits Category Probe SharedCat P3 Vol
open scoped ENNReal

variable {P : Probe.{0}}

variable {R : ℤ → P.RAb}

section

variable (s : Paired.Sums R) (i j : ZMod 2) (e : i+1=j)

private abbrev both := fun n => (s n).pt

private def past (e : i+1=j) : tot (both s) j ⟶ tot R i :=
  tot.lift fun n hn => tot.π _ (n+1) (by simp [hn, e]) ≫ Paired.πecho s n

private def delay (e : i+1=j) : tot R i ⟶ tot (both s) j :=
  tot.map (fun n => Paired.echo s n) i ≫ (tot.reindex (both s) _ _ e).inv

@[reassoc]
private lemma delay_π (n : ℤ) (hn : (n:ZMod 2)=i) :
    delay s i j e ≫ tot.π _ (n+1) (by simp [hn, e]) =
    tot.π _ n hn ≫ Paired.echo s n := by
  rw [← tot.reindex_hom_π _ i j e n hn]
  rw [delay, assoc, Iso.inv_hom_id_assoc, tot.map_π]

lemma forward {n : ℤ} (e : i+1=j) (h : ((n+1:ℤ):ZMod 2)=j) : (n:ZMod 2)=i := by
  rw [← e, Int.cast_add, Int.cast_one] at h
  exact add_right_cancel h

private def comb (e : i+1=j) :
    SumFrame (tot R i) (tot R j) (tot (both s) j) where
  fst := past s i j e
  snd := tot.map (fun n => (s n).snd) j
  inl := delay s i j e
  inr := tot.map (fun n => (s n).inr) j
  inl_fst := by
    apply tot.ext; intro n hn
    simp [past, delay_π_assoc _ _ _ _ n hn]
  inl_snd := by
    apply tot.ext; intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m=n+1 := ⟨m-1, by omega⟩
    simp [delay_π_assoc _ _ _ _ n (forward _ _ e hm)]
  inr_fst := by apply tot.ext; intros; simp [past]
  inr_snd := by apply tot.ext; intros; simp
  total := by
    apply tot.ext; intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m=n+1 := ⟨m-1, by omega⟩
    simp [delay_π _ _ _ _ n (forward _ _ e hm), past,
      ← Preadditive.comp_add, Paired.echo_total]
end

section

variable (s : Paired.Sums R) (B : ∀ n, Subobject (R n))

private abbrev sums : Paired.Sums (jar B) :=
  fun n => (s n).subSum _ _

private lemma arrow (n) : (split s B n).arrow =
    laneMap (sums s B) s (fun k => (B k).arrow) n :=
  (s n).subSum_arrow ..

def read (i : ZMod 2) (n : ℤ) (hn : (n:ZMod 2)=i) :
    tot (jar B) i ⟶ R n :=
  tot.π _ n hn ≫ (B n).arrow

lemma split_frame (i j : ZMod 2) (e : i+1=j) :
    ∃ a : SumFrame (tot (jar B) i) (tot (jar B) j) (jars_tot s (split s B) j),
      (∀ n hn, a.fst ≫ read B i n hn = echo s (split s B) n (by simp [hn, e])) ∧
      (∀ n hn, a.snd ≫ read B j n hn = hd s (split s B) n hn) := by
  refine ⟨comb (sums s B) _ _ e, fun n hn => ?_, fun n hn => ?_⟩
  · erw [read, echo, test, assoc, arrow, laneMap,
      Paired.map_πecho (sums s B) s (fun n => (B n).arrow), ← assoc (tot.π _ (n+1) _)]
    dsimp only [comb, past]
    erw [tot.lift_π_assoc]
    rfl
  · erw [read, hd, test, assoc, arrow, laneMap, BinSum.map_snd]
    dsimp only [comb]
    erw [tot.map_π_assoc]
    rfl

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
